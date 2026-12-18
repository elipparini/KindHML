# KindHML — verification of smart contracts against CHML properties

KindHML encodes a contract and a CHML property (a Hennessy–Milner-style formula) into a Lustre
transition system with an invariant property, and checks it with the Kind 2 model checker.
The encoding follows the paper (Sect. "Encoding in first-order logic"); `DESIGN.md` maps the
paper's definitions to the modules and lists the deviations.

## Prerequisites

- Python 3.8 or newer, and the packages in `requirements.txt`:
  `python3 -m venv .venv && .venv/bin/pip install -r requirements.txt`
  (ANTLR runtime 4.13.2, z3, pytest).
- Kind 2 (tested with v2.3.0), as `./kind2/kind2`, or `$KIND2`, or on the `PATH`.
- cvc5 on the `PATH` or `$CVC5` (recommended); z3 comes with the `z3-solver` package. Other
  solvers are optional (`--solvers` below).

## Usage

```
python3 src/kindHML.py <contract.sol> <Property|ALL> [n_participants|any] <timeout> [options]
```

- `n_participants`: number of user addresses (EOAs) besides `null` and the contracts, or
  `any`: a verdict for every number of users (see `--users_mode`). Without it, the default is
  `any`.
- `timeout`: time limit per property, in seconds; 0 for no limit (the search then goes on until
  there is a verdict).

Examples:

```
python3 src/kindHML.py contracts/bank/bank.sol Additivity 2 60
python3 src/kindHML.py contracts/vault/vault_v2.sol ALL 2 30 --certificate certs
python3 -m kindhml.certcheck certs        # from src/, or with PYTHONPATH=src
```

A refuted property is reported as `invalid after N transactions`: `N` is the number of
transactions of the counterexample found, from the initial state, constructor calls included.
A counterexample of the fuzzer is printed with its initial state (the balances and the block
number) and its transactions; one of Kind 2 or `reach` is printed so with `--certificate`.
When the counterexample comes from bounded model checking (method `kind2-BMC`), no
counterexample with the same number of users has fewer transactions; with the other methods
(`reach`, `fuzz`, Kind 2's other engines), one may have.

Options:

- `--only_lus`: only write the Lustre encoding.
- `--certificate DIR`: write a certificate of each verdict into `DIR/<contract>/<property>/`
  (`certificate.json`, `summary.txt`, and the obligations: Lustre programs or SMT-LIB
  scripts), which `python -m kindhml.certcheck DIR` checks (`CERTIFICATES.md`): for invalid,
  a counterexample, which the checker replays; for valid, a derivation (Houdini, checks on
  free states, Kind 2, instances, cutoffs), whose obligations the checker builds again and
  gives to Kind 2 or z3. Kind 2 may need much longer to build a counterexample than to find
  it, so a property can then need a larger budget. In paired runs the option added 2-8% to the
  time (`CERTIFICATES.md`, Sect. 8). Replaces `--cex` (removed 2026-12-18).
- `--solvers S1,S2,...`: the SMT solvers of the checks. Known: `z3`, `cvc5`, `n2l2`
  (`$N2L2`, or `n2l2` / `n2l-rs` on the `PATH`) and `yicesqs` (`$YICESQS`, or `yicesqs` on the
  `PATH`). Default: the known ones installed. The tool decides which checks each solver gets
  (`src/kindhml/solvers.py`): with z3 and cvc5, the best combination measured. z3 is also used
  internally whatever the list (it comes with the `z3-solver` package).
- `--solver_command 'NAME=COMMAND'`: defines another solver, which joins `--solvers`.
  `COMMAND` runs it on an SMT-LIB file, with `{file}` and optionally `{seconds}` or `{ms}` for
  its time limit, e.g. `'bitwuzla=bitwuzla --time-limit={ms} {file}'`. It must print `sat`,
  `unsat` or `unknown`, and the model for `(get-model)`. Its models are checked by z3, its
  `unsat` answers are not (its soundness is the user's responsibility). Repeatable.
- `--solver auto|z3|cvc5|...`: the solver of Kind 2's search on the transition system only;
  `auto` (default) takes the order from `--solvers` (cvc5 for at most half of the budget, then
  z3).
- `--mode inline|levels|exists|subst`: encoding of modalities (default `inline`, see
  `DESIGN.md`).
- `--expand address,method|none`: expand quantifiers over these finite types (default both).
  `method:N` expands the method quantifiers only while the copies of the formula they make
  (the product of the numbers of methods of the nested expanded ones) are at most `N`
  (default 32); the outer quantifiers are expanded first, the others stay quantified.
- `--strategy portfolio|kind2`: `portfolio` (default) proves the file's invariants, checks
  each property on an arbitrary state satisfying them, searches for the state that refutes it,
  and runs Kind 2 on the transition system, in rounds with doubling budgets; `kind2` only
  runs Kind 2 on the transition system. See `DESIGN.md`, Sect. 6.
- `--cores N|auto|0`: the cores of a check. `auto` (default): every CPU the process may run on
  but one; `N`: N of them; the run is pinned to these CPUs, and Kind 2 and its solvers run on
  them too. With N >= 2, the sides of a check (its numbers of users, the instances of an
  existential over a method) run in parallel. `0`: one process, not pinned (the behaviour
  before the option). With `tests/run_all.py`, `results.csv` reports the CPU time of each
  check (`cpu`, of which `cpu_solvers` in the solvers) and its cores.
- `--no_invgen`: do not generate candidate invariants (only those of the file are used).
- `--no_user_invariants`: do not use the declared invariants (of the file, or of the spec and
  lemmas of a benchmark family) as candidates for the proofs; they are still verified.
- `--no_lemmas`: do not load the lemmas file of a benchmark family.
- `--print_invariants`: print the invariants proved (declared and generated).
- `--color auto|always|never`: colors in the messages (valid in green, invalid in red,
  unknown and timeout in yellow, errors in magenta). `auto` (default) uses colors only on a
  terminal, and not when `NO_COLOR` is set. The files in `out_results` never contain colors.
- `--invariant_phase SECONDS`: prove the invariants (Houdini) in a phase before the
  properties, with this time limit. By default (0) there is no phase: Houdini is one of the
  tasks of each check, with the fuzzer and Kind 2, and the properties of a file share its
  progress.
- `--from_scratch`: check each property from scratch, without the invariants or other results
  of the properties before it (for measuring the time of each property alone).
- `--kind2_invariants none|assert|property`: once Houdini has proved the invariants, give
  them to Kind 2 on the transition system, as Lustre assertions (sound, since they hold in
  every reachable state) or as one property that Kind 2 proves first; `none` (default): only
  the built-in lemma. See `DESIGN.md`.
- `--users_mode combined|exact|parameterized`: the numbers of users of the checks (`DESIGN.md`,
  Sect. 7). `parameterized` runs each check with its own cutoff (a number of users at most
  `n_participants`), and reports for which numbers of users each verdict holds (a proof by
  invariants: every n from a cutoff on); `exact` runs the checks with `n_participants` users;
  `combined` (default) runs both in turn, and stops at the first verdict for
  `n_participants` users. With `any` users, a property is valid if it is proved for every n
  from a cutoff on (parameterized) and with each smaller number of users (exact; or, if no
  address variable is universal in the negation of the property, by a proof with more users,
  `DESIGN.md`, Cor. 7.8); a counterexample with any number of users refutes it; without a cutoff, the property is
  checked with 1, 2, 3, ... users in turn, and the verdict is "true up to m users" if no
  counterexample is found. `any` needs `combined` or `exact` (the latter checks 1, 2, 3, ...
  users only). `--parameterized` is `--users_mode parameterized`.
- `--smt_trace DIR`: save the SMT-LIB instances of the solver calls into `DIR`, by logic: in
  `DIR/<logic>/incremental/`, the scripts that Kind 2 sends to its solvers (Kind 2's
  `--smt_trace`), cleaned; in `DIR/<logic>/standalone/`, one script per check-sat, with the
  assertions in scope and the assumptions asserted (pruned of the inactive activation literals
  and of the unused declarations, with the same answer), and the queries sent to z3 directly. Each file is named
  after its origin (`<family>-v<N>__<Property or invariants>__call<k>-<stage>__<engine>__<solver>`,
  then `__q<i>` for the i-th check-sat of a trace, then the logic), its logic is computed from
  its content (e.g. QF_NIA, NIA, QF_LIA), and identical files are written once.
  `DIR/MANIFEST.csv` has one row per file (origin, logic, answer, duplicates), and
  `DIR/sources/` the Lustre input of each Kind 2 call. The files are written after each
  property, from the raw calls kept in `DIR/raw/` (also those of the parallel workers, and
  those stopped); `python -m kindhml.smt_trace DIR` writes those left by an interrupted run.
  See `src/kindhml/smt_trace.py`.
- `--smt_trace_logics L1,L2,...`: with `--smt_trace`, save only the files in these logics,
  e.g. `QF_NIA,NIA` for nonlinear integer arithmetic.

Each property's Lustre file is saved in `out_lus/<contract>_<Property>_<n>_<timeout>.lus`, and its
verdict in `out_results/<contract>_<Property>_<n>_<timeout>.out`. The verdict is compared with the
ground truth of the property. For a contract of a benchmark family (a directory with `spec.hml`,
see `contracts/README.md`), the properties and the ground truth come from the files of the family.
Otherwise, the properties follow the contracts in the same file, and the ground truth of a
property is a comment `// @groundtruth: True|False` right before it, or else the
suffix `_true`/`_false` of its name.

Each Kind 2 run, with its solvers, is placed in a `systemd-run --user` scope, which limits
their memory to the smaller of 3 GB and half of the available memory (or
`$KINDHML_MEMORY_GB`) and is stopped at the end of the run. Without systemd, the processes are
killed at the end of the run and the memory limit is per process.

## Input language

```
contract Bank {
    mapping (address => int) funds;
    function deposit() payable { funds[msg.sender] += msg.value }
    function withdraw(int amount) {
        require(amount > 0 && amount <= funds[msg.sender]);
        funds[msg.sender] -= amount;
        msg.sender.transfer(amount)
    }
}

// @groundtruth: True
property Liquidity {
    forall a : address . forall n : int .
    (is_EOA(a) && n >= 0 && n <= funds[a]) ->
    exists f : method . exists args : calldataargs .
    << a : Bank . f(args) $ 0 >> balance[a] == old(balance[a] + n)
}
```

Types of fields and parameters: `int`, `uint`, `real`, `bool`, `address`,
`mapping (address => T)`. An `int` can be used where a `real` is expected (the tool
converts it); a `real` cannot be used as an `int`. Real literals are written `0.5`; `%` is
not defined on reals; `a / b` is the division of reals if an operand is real, and the
Euclidean division otherwise (so `r = n / 2` with `n : int` converts `n div 2`, with a
warning). Balances, `msg.value` and amounts are `int`, or `real` if the file starts with
`pragma balance real;` (see `tests/contracts/real_balances.sol`).

Formulas: `forall`/`exists x : T .` with `T` in `int, uint, real, bool, address, method,
calldataargs`; modalities `<< sender : Contract . f(args) $ value @ blocks >> φ`, where
`blocks` (a uint, 0 when omitted) is the increase of the block number made by the
transaction; `old(e)`; `lastReverted`; `is_EOA(e)`; `balance`, `balance[a]`,
`block.number`, contract fields; `sum(m)`, the sum of a mapping `m` (or of `balance`) over
all addresses.

Besides properties, a file may declare invariants, `invariant Name { φ }`, with `φ` without
modalities, required where all contracts are constructed. The tool also generates
candidate invariants from templates (signs, bounds, totals such as `sum(m) == total`, ...).
It proves those that are inductive and assumes them when it checks the other properties (see
`tests/contracts/swap_pool.sol`); this helps much with nonlinear arithmetic. The names of
properties and invariants that start with `_` are reserved for the tool.

A file may contain several contracts, which can call each other (no cycles):
`Token.mint(msg.sender, n) $ msg.value` calls `mint` of contract `Token`, transferring
`msg.value` tokens with the call. With several contracts, properties write `C.x` for a field `x` of
`C` and `C.balance` (or `balance[C]`) for its balance; see `tests/contracts/calls.sol`.

## Tests and experiments

```
.venv/bin/pytest -m "not kind2 and not slow"   # front end, Trans differential test (seconds)
.venv/bin/pytest -m slow             # differential test of the formula encoding (minutes)
.venv/bin/pytest -m kind2            # with Kind 2, one job at a time (minutes)
.venv/bin/python tests/run_all.py --timeout 20 [files or directories]
bash run_experiments.sh              # the benchmarks of the paper
```

Without files, `tests/run_all.py` runs every task (a property of a contract file) of
`contracts/regression` and of the benchmark families. The tasks can be restricted with
`--families bank,vault`, `--versions 1,3` (`<name>_vN.sol` is version N, `<name>.sol` version
1), `--properties Liquidity,...` and `--tasks FILE.csv` (columns `file` and `property`, as in the
`results.csv` of a run, or `contract` and `property`, as in a `groundtruth.csv`); the
restrictions combine. Without `--participants`, the tasks are checked for every number of
users (`--participants any`). `--list` prints the selected tasks without running them.
Each task runs in a child process, stopped with its Kind 2 runs at `--task_timeout` seconds
(default 2 x `--timeout` + 300; 0: no limit), since the time limit of a check is only checked
between its steps. A family of `--families` must contain a selected file.
`tests/run_all.py --out DIR` saves the run in `DIR`: `results.csv` (one row per task; the
column `transactions` gives the transactions of the counterexample of a refuted property),
`run.log` (the output, with the invariants proved for each file) and `info.txt` (the command,
the date, the git commit and the versions of Kind 2, Z3 and cvc5). `--smt_trace DIR` and
`--smt_trace_logics` save the SMT-LIB instances of the run, as for `src/kindHML.py`; the
shards of a run may share `DIR`.

`tools/gen_parser.sh` regenerates the parser from `src/kindhml/grammar/KindHML.g4`.
