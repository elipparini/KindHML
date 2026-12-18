# KindHML v1 — Design

This note maps the definitions of the paper (`main.tex`, Section "Encoding in first-order logic",
file `encoding-fol.tex`; Appendix `appendix-correctness.tex`) to the modules of the tool, and lists
every point where the tool departs from the paper.

## 1. Pipeline

```
source .sol --(ANTLR: grammar/KindHML.g4)--> parse tree --(builder)--> AST
   --(typecheck)--> typed AST --(desugar)--> core contract + core formula
   --(encode_trans)--> Init, Trans_f, Trans_C, Trans      (Lustre functions)
   --(encode_formula)--> Phi(phi)                          (Lustre property)
   --(lustre printer)--> .lus --(kind2 -json)--> verdict
```

| Module | Paper counterpart |
|---|---|
| `grammar/KindHML.g4`, `builder.py`, `ast.py` | Fig. `fig:contracts:syntax`, logic syntax (Section "logic") |
| `typecheck.py` | typing judgement Γ,n ⊢ e : T of the logic; assumptions A3, A6 |
| `desugar.py` | `initPay`; `require(¬constructed_C)`/`require(constructed_C)`; `def(s)` guards (A3, App. `app:correctness:transition`); unfolding of contract calls (A4) |
| `encode_trans.py` | `Init`; levels and `S^i(s)` (Table `tab:statement-to-fol`); `Trans_f`, `Trans_C`, `Trans`, `Revert` |
| `encode_formula.py` | modal tree and `Φ^{V,E}` |
| `lustre.py` | "direct transcription" into Lustre (not detailed in the paper) |
| `kind2.py` | invariant check of `Φ(φ)` w.r.t. `(Init, Trans)` (Theorem `thm:soundness`) |
| `reference.py` | the operational semantics (Figs. `fig:semanticsExpr`, `fig:semanticsSt`, transactions, flagged states), used only for testing |

## 2. Lustre shape of the encoding

Experiments with Kind 2 v2.3.0 (see `PROGRESS.md`, Milestone 1) fix the following shape.

* `type address = enum { null, <C1>, ..., u1, ..., un }` (contract addresses and `n` user addresses).
* `type proc = enum { <C>_<f>, ... }`.
* Maps `address => τ` are records with one field per address (Kind 2 cannot inline functions
  over arrays inside quantified properties). `balance` is such a map.
* Numbers are Lustre `int`, or `real` for the type `real` (Sect. 5).
* `St` is a record with one field per state variable of `StateVars` (`balance`, `constructed_C`,
  the contract fields, `revert`, optionally `block_num`).
* `Tx` is a record with one field per transition variable of `TransVars` (`sender`, `cx`, `fx`,
  `value`, one field `f_x` per parameter of each procedure, optionally `blocks`, the
  increase of the block number).
* For each procedure `f`, a Lustre `function trans_<C>_<f>(s: St; t: Tx) returns (r: St)`
  whose local variables `l1, ..., lm` are the levels `StateVars^1..StateVars^m`; its equations are
  exactly `S^0(s0; s)`, and `r` is the ITE of `Trans_f`.
  Kind 2 inlines these functions, which performs the substitution yielding `χ_v`.
* `function trans(s: St; t: Tx) returns (r: St)` is the switch of `Trans` / `Trans_C`.
* The main node has inputs `t: Tx` and the initial user balances, and a state stream
  `s = init -> pre trans(s, t)`; `Init` constrains the initial balances by an `assert`.
* The Kind 2 property is `--%PROPERTY "<Property>" (∧_C s.constructed_C) => Φ(φ)`.

### Contract calls

A call `D.g(e1, ..., ek) $ e` in a procedure of C is unfolded (Sect. `sec:encoding:contract`):
the desugaring replaces it by `Unfold(C, D, g, ē, e, body)`, where `body` is initPay (a
transfer of `e` tokens from C to D if `g` is payable, `require(e == 0)` otherwise), the
guard `require(constructed_D)`, the uint guards, and the body of `g`, itself desugared
(nested calls are unfolded recursively; a cyclic call graph is rejected, A4).
"Evaluated at the call point" is implemented without extra variables: at level i, the
encoder computes the terms of ē and e at level i, and encodes `body` from level i in a
*frame* where `msg.sender` is D's caller C, `msg.value` is the term of e, and each parameter
of g is the term of its actual parameter. So an argument such as `balance` denotes the
balance before the transfer of `e`. The division guard of a call covers ē and e
(Appendix `app:correctness:transition`). The guard on the sender, `require(is_EOA(sender))`,
belongs to the transaction (`desugar.procedure`), not to the body (`desugar.callee`): in
an unfolded call, the sender is the calling contract.

### Lemmas

Kind 2's invariant generator does not work on quantified properties, so properties whose proof
needs an auxiliary invariant fail. The tool adds to every Lustre program the
quantifier-free property `_lemma_balances_nonnegative` (true in every system: Init makes
balances nonnegative and transfers require 0 <= amount <= balance); Kind 2 proves it and uses
it in the induction for the property (e.g. `tests/contracts/calls.sol` Buy_mints: unknown after
60 s without it, valid in 6 s with it). `KINDHML_LEMMAS=0` disables it.

### Encoding of formulas (`encode_formula.py`)

The modal tree of the paper is built during the recursion: a node `V` is a state term (the
copy `SVars^V`) with a pointer to its parent, and `old(e)` at `V` is encoded at the parent.
For the edge `E` labelled `⟨e_s : C.e_f(ē) $ e_v @ e_Δ⟩`, the transition variables are the
record literal `Tx { sender = Φ(e_s); cx = C; fx = Φ(e_f); value = Φ(e_v); <EqParams>;
blocks = Φ(e_Δ) }` (`e_Δ` is 0 when omitted); the parameters of other procedures get an
arbitrary value (Trans does not depend on them). The only transition variables that remain
existentially quantified are the parameters of `h()` (a `method` variable without argument,
extension).

The child state `SVars^{V'}` is obtained in one of four ways (`--mode`):

* `inline` (default): the term χ(SVars^V, TVars^E), computed by substituting the levels
  (`S^i`) in Python (`lustre_subst.py`), with constant folding. This is the substitution of
  χ_v described at the end of Sect. `sec:encoding:contract`; it is equivalent to the paper's
  ∃SVars^{V'} since Trans is a function (Lemma `lem:transition`).
  A large next state gets fresh state variables s' with s' = next state (2026-10-24): the
  terms of nested modalities share subterms in Python, but the Lustre text, and every traversal
  as a tree, does not. With a method variable that is not expanded, the next state is an ite over
  all the procedures, and each such modality multiplies the size of the term by 70-80 (copies of
  lending-simple-real `Liquidation_attack_any`, 2 users: 4,200, 375,000 and 31 million nodes; its
  encoding did not end, and hung the cluster runs). A next state that a nested modality whose
  method is a variable takes as input is bound if it has more than `INLINE_BOUND` = 5,000 nodes,
  any other if it has more than `LAST_BOUND` = 10^6. Measured on all the properties with nested
  modalities (2 and 6 users): the inputs of `Liquidation_attack_any` have 37,000-3.3 million
  nodes, all the others at most 14,800 (AMM `Sandwich*` 2,900-7,300, lending
  `Liquidation_defence*` 4,200-14,800); a bound of 20,000 still left an input of 11,800 nodes
  before a method variable (150 s, 10 million nodes), 5,000 gives 12 s and 0.8 million. A first
  version bound every input of a nested modality above 5,000 nodes: the AMM `Sandwich*`
  properties (methods given) were bound too, and two refutations close to the time limit got
  slower (amm_real_v4 `Sandwich`: 238 s, then 308 s with ∃s', unknown at 600 s with ∀s'). Without
  parameters to quantify, s' is universal (∀s'. s' = t → ψ, equivalent to ∃s'. s' = t ∧ ψ since
  s' is determined): in positive position it becomes an input of the check, and the query has
  no quantifier. `free_vars` is memoized by node identity. The encoders stop at the time limit
  of the check (`lustre_subst.DEADLINE`, checked by `FormulaEncoder.phi` and `Inliner.run`,
  `EncodingTimeout`): the check is then unknown.
* `levels`: the paper's literal form: ∃ over fresh scalar copies of the levels SVars^1..m and
  of SVars^{V'}, constrained by the equations of Trans written on these scalars. This is also
  what the old tool did. Performance is similar to `inline`.
* `exists`: ∃SVars^{V'}. SVars^{V'} = trans(SVars^V, TVars^E), calling the Lustre function.
* `subst`: SVars^{V'} := trans(SVars^V, TVars^E). Kind 2 hits an internal assertion
  (`lustreAstNormalizer.ml`) on nested calls inside quantifiers.

Quantifiers over the finite types `address` and `method` are expanded into finite
conjunctions/disjunctions (A1; `--expand`). This matters: with symbolic senders, the revert
conditions of the transaction guard on the sender (`is_EOA(sender)`) occur under the inner
quantifiers, and the solvers fail to find witnesses of outer existentials (e.g. regression
`additivity` P1: unknown after 30 s without expansion, valid in 0.2 s with it).
Nested method quantifiers multiply the copies, each with the transitions of its
modalities: three free calls of the 10 methods of lending-simple-real give 1000 copies, whose
encoding did not finish in 5 minutes. So a method quantifier is expanded only if the
product of the numbers of methods of the expanded method quantifiers around it, and of
its own, is at most a bound (`--expand method:N`, default 32: every benchmark property so far
has at most 11 copies; two free calls of lending-simple-real, 100 copies, took 22 s to encode
instead of 3 s). The outer quantifiers are expanded first; the others stay quantified.
Neither choice is better on every property (30 s per property): with expansion, price-bet
`Liquidity` and lending-simple-real `Liquidation_defence_exists` are proved and are not without
it; without expansion, two-donatees `P3c_true` is proved and is not with it.
Quantifiers over records break Kind 2's BMC and k-induction, so an `args` variable is expanded
into one scalar per element of `ParamVars`, as in the paper; unused scalars are dropped.

### Running Kind 2

One Kind 2 job at a time. Kind 2 starts its solvers in other process groups, and solvers it
leaves behind are reparented when it exits; so each run is a named `systemd-run --user`
scope (a cgroup, which also caps memory at 3 GB), stopped at the end of the run. Without
systemd, the runner records the descendants of Kind 2 while it runs and kills them.

The runner reads Kind 2's plain-text output, with `--print_cex false`. In JSON mode Kind 2
always builds the counterexample (the values of every stream of every function instance),
and it cannot be interrupted while doing so. On `tests/contracts/calls.sol`
Relay_never_reverts (three contracts), BMC finds the counterexample 7 s after the start,
but the JSON answer is printed at 25 s; with a budget of 20 s the verdict was lost. JSON
output is used only where the values of a counterexample are needed: with `--certificate`
(which replaced `--cex` on 2026-12-18), and inside the tool (the target of `reach`, the final
state of a counterexample with ghost sums).

### Solvers

With cvc5, on many properties that have a counterexample, Kind 2's inductive step crashes
(`Ltree.fold : quantified term`) and Kind 2 then stops BMC as well, so that only IC3 may
still find the counterexample (the old tool filtered this error out). With z3, BMC finds
counterexamples; on many valid properties cvc5 is faster. `--solver auto` (default) runs
cvc5 for at most half of the budget and then, if it gives no verdict, z3 for the rest
(benchmarks with a budget of 120 s: 3 min 51 s in total, against about 16 min for z3 first).

**cvc5 with MBQI alone** (solver `cvc5-mbqi`, `kind2.cvc5_mbqi`, 2026-11-02). Kind 2 runs
cvc5 with fixed options (`--incremental --ext-rew-prep=use --mbqi --full-saturate-quant`), and
has no option to add any. For the solver `cvc5-mbqi`, KindHML passes Kind 2 a wrapper
(`--cvc5_bin`, `src/kindhml/bin/cvc5-mbqi`) that adds `--no-cegqi --no-sygus-inst`:
model-based instantiation alone. This is the strategy that cvc5's portfolio uses for quantified
nonlinear integer arithmetic. The portfolio itself is off in incremental mode, the only mode
Kind 2 uses: `--portfolio-dry-run` lists one empty strategy. On files, `--use-portfolio` answers
but prints no model.

The two options trade proofs for models, so `cvc5-mbqi` is used only where the hard queries are
satisfiable: in the checks on free values of a property with an existential over integers
(`verify.INT_WITNESS_SOLVERS`, first, then z3). Kind 2's search on the transition system,
Houdini and the other checks keep Kind 2's options. Measurements (cvc5 1.4.2):
* on the 98 queries of our benchmarks that z3 and cvc5 left open in the long runs (all
  satisfiable), 60 s each: none solved with Kind 2's options, 83 with the wrapper; on 7 checks on
  free values of the AMM int properties (no premises), the wrapper decided all 7 in 0.1 s, with
  models, Kind 2's options none in 20 s, z3 4 (2026-11-02);
* with the wrapper for every cvc5 call, in two full runs (PROGRESS.md 2026-10-30): no verdict
  lost; amm_int `Sandwich_slippage` refuted (unknown without); 0.70 of the time on the integer
  families;
* but with the wrapper for every cvc5 call, Kind 2's search no longer proved the regression
  property additivity `P1_true` with 1 user in 20 s (`test_cutoff.py`, twice; with Kind 2's
  options, twice proved): its induction queries need CEGQI.

`KINDHML_CVC5_OPTIONS=kind2` makes `cvc5-mbqi` cvc5 with Kind 2's options;
`KINDHML_INT_WITNESS_SOLVERS` sets the solvers of those checks (default `cvc5-mbqi,z3`).

**The solvers of a run** (`--solvers`, `--solver_command`, `src/kindhml/solvers.py`,
2026-11-22). The user lists solvers (default: the known ones installed: z3, cvc5, n2l2,
yicesqs); a solver the tool does not know is defined by a command line on an SMT-LIB file. The
tool decides which solvers each kind of check gets (`solvers.plan`):
* the race R: one step of the solver adapter (`adapter.py`, which poses as z3 for Kind 2), in
  which the first answer wins, of z3's session with Kind 2's commands (if z3 is listed),
  cvc5 with MBQI alone (if cvc5 is listed), n2l2 (only without cvc5), and every defined
  solver; yicesqs (only without cvc5) follows R as a later step, as it needs several runs per
  query;
* on integer contracts: checks on free values R; with an existential over integers,
  `cvc5-mbqi` then R; Houdini z3, cvc5; Kind 2's search cvc5, z3 (the listed ones; none: R);
  quantifier-free queries in the adapter: z3's session;
* on real contracts (`verify.uses_reals`): the lists before the option, restricted to the
  listed z3 and cvc5, followed by the race of the other solvers that read reals, if any;
* when R is z3 or cvc5 alone, the adapter is not used: the lists before the option, restricted.

With z3 and cvc5 this is, on integer contracts, the best configuration measured on the integer
families (run bc26 of 2026-11-21: 4.6% less time than before, the same verdicts, the gain
reproduced), and on real contracts the configuration before, which the study of the real
families kept (2026-11-22: on their quantified queries z3 decides the most, yicesqs only
complements it, cvc5 adds nothing, n2l2 does not read reals). The default (all four solvers
detected) gave the verdicts of bc26 in the same time (run base34 of 2026-11-22). With n2l2 next
to z3 and cvc5 (run tri29), n2l2 answered no check first and the time was that of bc26, so n2l2
takes part only without cvc5 (`solvers.WITH_CVC5 = False`, decided 2026-11-22). z3 stays the tool's
internal engine whatever the list (the extension step, the direct path, the runs that rebuild
counterexamples, the checks of the models of other solvers). The variables
`KINDHML_AUTO_ORDER`, `KINDHML_FREE_SOLVERS`, `KINDHML_INT_WITNESS_SOLVERS`,
`KINDHML_HOUDINI_SOLVERS` and `KINDHML_ADAPTER_QF` override one role each (experiments).

## 3. Assumptions of the paper (A1–A7) and how they are enforced

* A1 (finite addresses/methods): `n_participants` user addresses from the command line
  (with `--parameterized`, possibly fewer; Sect. 7).
* A2 (maps indexed by addresses): type checker.
* A3 (guarded divisions in formulas): def-guards in contracts; in formulas, the type checker
  adds the guard d != 0 -> ψ around the atom ψ (or the modality whose label divides) of each
  unguarded division, with a warning (`typecheck.guard_divisions`, 2026-10-29).
* A4 (acyclic calls): desugaring rejects cycles.
* A5 (transaction guards): `desugar.py` adds them explicitly.
* A6 (no `sender`/`value` in formulas): type checker.
* A7 (each `args` variable in exactly one modality): dropped on 2026-10-29. A value of type
  `args` is a record with one component per parameter of every procedure (the paper's
  semantics since then), so several modalities may use the same variable.

## 4. Choices of the tool and deviations from the paper

Choices first recorded as `\CL` notes and now stated in the paper (after M5, with the user):

1. **uint** (Sect. `sec:contracts`). A field or parameter of type `uint` is an integer. An
   assignment of a negative value to a `uint` field reverts; a negative actual value for a
   `uint` parameter reverts. Quantified `uint` variables, and the components of `args`
   variables for `uint` parameters, range over the naturals.
2. **Senders** (Sect. `sec:encoding:contract`, A5(iv)). A transaction is sent by a user:
   it starts with `require(is_EOA(sender))`, i.e. the sender is neither `null` nor a
   contract. Unfolded contract calls have no such guard (see Contract calls).
2b. **Init.** Every address, contracts included, has a nonnegative initial balance.
2c. **Domains** (Sect. `sec:logic:syntax`). Address quantifiers range over all addresses
   except `null`; method quantifiers over the procedures other than the constructors (a
   constructor can still be named explicitly in a modality). The predicate `is_EOA(e)`
   (tool only, not in the paper) holds iff `e` is neither `null` nor a contract address.
   A transaction may pass `null` as an address argument: in the steps of Houdini (query
   Q_f), the address parameters range over `null` too (`Quant.nullable`), and only the
   sender excludes it.

Deviations, still recorded as `\CL` notes in the paper where relevant:

3. **block.number** (decided with the user; a `\CL` note gives the plan for the paper).
   State variable `block_num` (initially any value ≥ 0) and transition variable
   `Tx.blocks`, the *increase* of the block number. A transaction starts with
   `require(Tx.blocks >= 0); block_num := block_num + Tx.blocks`, before `initPay`; as for
   any state variable, a revert restores the old value (also of `block_num`). In a modality
   the increase is `@ e` (a uint; 0 when omitted), so formulae quantify it explicitly,
   e.g. `∃d : int` for drainability and `∀d : int` for non-inflation, as in the paper's
   Vault formulae (a negative `d` only makes the transaction revert). Earlier versions
   quantified the block existentially in every modality, which makes universal properties
   vacuous (examples.tex, `\CL` analysis note).
4. **`h()` with a method variable.** Allowed; the parameters are existentially quantified
   (this is what the literal `∃TVars^E` of the paper gives when `EqParams` is empty).
4b. **Division** is Euclidean (SMT-LIB `div`/`mod`); the paper does not fix the rounding.
   In contracts, expressions are strict: a division by zero anywhere in a statement's direct
   expressions reverts, also under `&&`/`||` (this is `def^i(s)`).
6. **Unconstructed states.** The checked property is `(∧_C constructed_C) → Φ(φ)`, i.e. `φ` is
   required only in reachable states where all contracts are constructed.
7. **Reals** (extension, not in the paper). See Sect. 5.
8. **Invariants and checks on free states** (extension, not in the paper). See Sect. 6.
9. **Parameterized mode** (extension, not in the paper): checks with the cutoff on the
   number of users, and sums as state variables. See Sect. 7.

## 6. Invariants and the portfolio strategy (`invariants.py`, `verify.verify`)

Kind 2 checks `Φ(φ)` on the reachable states of `(Init, Trans)`, by BMC and k-induction
through `Trans`. This fails when `Trans` is nonlinear and `φ` holds only because of facts
about the reachable states: on a constant-product swap pool in reals, even the concrete
round trip `swap0(10); swap1(out)` from reserves (100, 100) stays unknown, because Kind 2
must establish, through the nonlinear swaps, that wallets and reserves are nonnegative.

**Invariants.** A file may declare `invariant I { ψ }`, with ψ a formula without
modalities, required, like a property, in the reachable states where all contracts are
constructed. The candidates are the declared invariants and the generated ones (below).
Built-in facts, true in every system, are assumed without checks: balances are
nonnegative; the fields of an unconstructed contract have their default values (only the
procedures of a contract assign its fields, and all but the constructor require it to be
constructed); with several contracts, the order of construction: if every constructor call of
C that succeeds calls a procedure of D, then constructed_C → constructed_D (the call requires
constructed_D, and no contract calls a constructor). A candidate I is guarded by the
construction of the contracts whose fields it mentions (all of them if none),
`(∧_{C ∈ cs(I)} constructed_C) → I`, which implies the invariant and holds in the initial
states. With the guard on all the contracts, the step of the last constructor starts from a
state where the candidates say nothing about the contracts already constructed: on a lending
protocol with an AMM as price oracle (three contracts), Houdini proved none of them, not even
the nonnegativity of the wallets (2026-11-28). With one contract, the queries are unchanged.
A guard can also make an invariant non-inductive: on the same protocol, Reserves_backed
(`Tokens.t0[Lending] >= Lending.res0 && Tokens.t0[AMM] >= AMM.r0 && ...`) names the three
contracts, Lending can be used before the AMM is constructed, and at the step of the
constructor of the AMM the guarded candidate says nothing about Lending; without the guard it
is inductive (2026-12-13). So, with several contracts, each declared invariant I also has an
unguarded variant `I__unguarded` (`invariants.unguarded_variants`; `KINDHML_UNGUARD=0` turns
them off): required in every reachable state, it implies I, and a row of I is proved if I or
its variant is. Its initiation is checked first (`Checks.initiation_check`: a free state with
no contract constructed and the default fields, which over-approximates Init, implies it); a
variant not initial, or not inductive, is dropped, and I keeps its guard. This was found on
these rows.
The largest inductive subset C is found by Houdini (Flanagan, Leino 2001):
* initiation is trivial for the guarded candidates (no contract is constructed in the initial
  states), and checked for the unguarded variants;
* the step, for each procedure f (constructors included), is one query on free values,
  without the transition system: `C(s) ⇒ Φ(∀a, x̄, v. ⟨a : C.f(x̄) $ v⟩ (constructed → ∧C))(s)`,
  encoded like a modality so that only f is unfolded (with the whole `Trans` and `t.fx`
  fixed, each query took about 10 s);
* if it is refuted, its counterexample gives a free state satisfying C and the arguments of
  the call; the reference interpreter runs the call from that state (for every sender),
  and the candidates false afterwards are not inductive. The value and the numeric
  arguments are quantified outside the expanded address quantifiers (`Checks._after`), so
  that each is one input of the query: inside them, each had one input per copy, the replay
  read one copy only, and on lending-int (5 users) every replay of the constructor got a
  nonzero value and reverted, so that the undecided step dropped 151 generated candidates,
  and Houdini ended with none (2026-10-25); if none is identified, or the
  query is not decided, the step of f is checked with one property per candidate
  (slower: the inlined call is copied into every property; on the lending protocol, 71
  candidates were not decided in 64 s that way, while each conjunction takes 1-6 s);
* the candidates refuted in a pass are dropped together, and the steps are checked again;
  generated candidates still undecided after 16 s are dropped too, declared ones after 128 s
  (`DECLARED_STUCK_AFTER`): until 2026-12-03 they waited forever, so that a declared
  candidate whose step no solver decides kept Houdini from ending.

Houdini is one of the tasks of the checks (the task `invariants` of `_rounds`, in the lane
of the proofs), with the fuzzer and Kind 2 (2026-11-09): each side runs the Houdini of its
number of users, the sides in parallel with several cores. Until 2026-11-09 it ran once per
file, before its properties, as a phase with its own time limit (`prove_invariants`, now only
with `--invariant_phase SECONDS` in `run_all.py` and the CLI): the phase was sequential (CPU
time 0.57-0.90 of its wall time per file in the full run of 2026-11-08, with 8 cores), and a
property that the fuzzer refutes at once waited for it (lending_int_v3 `Borrow_safe`: 0.9 s
after a phase of 501 s). The phase had come when the time limit of a property was 60 s: within
the rounds of each property, Houdini did not finish on the lending protocol within 11
properties of 60 s, while alone it took about 110 s.

The proof task does not wait for Houdini (2026-12-03): while Houdini runs, it checks the
property on free states with the lemmas as the only premises (`early_proof`; fewer premises are
always sound), and once Houdini has ended, again with its invariants. A counterexample under
the lemmas only may be unreachable: it ends that attempt and gives no target to the search.
Until then, the proof task waited for Houdini, and only Kind 2 on the transition system ran
meanwhile; on lending-amm (run r3: 2 cores, 4 sides per row), Houdini did not end within the
3600 s of a row and no row was decided, while 8 rows that need no invariant had been proved
when Houdini still ended quickly by dropping every candidate; with the change, 12 of the 28
rows were proved (run r4).

The properties of a file share their Houdinis (`context`): a worker publishes the progress of
its Houdini after each pass that goes further (`_houdini_pass`: dropped candidates, procedures
done, the end), and the coordinator keeps it in the context of the check (`resume_houdini`),
also when the worker is stopped at the verdict of another one; the workers forked later and
the checks of the next properties build the same Houdini from it (`_entry`: the generated
candidates by their names, `invgen.named`, since the random states of the filter may differ
between processes) and go on from it. The progress is not sent to the live workers: its
messages (some KB) would fill the pipe of a worker in a long run of Kind 2, which reads none,
and block the coordinator; so the side with the cutoff and the witness side, which run the same
Houdini, run it each in its own worker. With `--from_scratch` (for the times of the
experiments), each property starts from an empty context.

A run killed by the memory limit says nothing about the candidates: the pass stops and a later
one tries again (under memory pressure, all the AMM candidates were once dropped as
undecided).

The properties assume the proved invariants minus the generated ones implied by other proved
ones (`invgen.minimize`, syntactic: `f >= 0` by `f > 0`, an implication by the equivalence,
`sum(m) <= f` by `sum(m) == f`, ...): fewer, stronger premises are faster for the solvers.
Minimizing before Houdini would lose candidates: `res0 > 0 -> sc0 > 0` is implied by
`(res0 > 0) == (sc0 > 0)`, which survives the fuzzer but is false (all the reserves can be
borrowed).

**Houdini's invariants in the program of Kind 2** (2026-11-09; `--kind2_invariants
none|assert|property`, default `none`; `lustre_for(assumed=...)`). Kind 2 on the transition
system otherwise gets only `_lemma_balances_nonnegative`, and its k-induction fails on a
property that holds only in the states satisfying the invariants (`total != -1` with
`total == sum(d)` and nonnegative entries: from `total = -1 - k`, k deposits of 1 reach -1, for
every k). With `assert`, once the Houdini of the side has ended, the program of Kind 2 asserts
the premise of Houdini's steps: the invariants proved (minimized as above), the lemmas, the
default fields of the contracts not constructed (`Checks.defaults`; without them, an
unconstructed contract with any fields refutes the induction of the invariants for every k)
and the bounds on the sums (`Checks.sum_axioms`). Each conjunct holds in every reachable state
of the system with the users of Kind 2 (in parameterized mode, the invariants hold from the
cutoff of Houdini on; otherwise for its own users only, and they are not used with others; the
ghost sums are the sums of the maps there), so the assertion removes no path: BMC finds the
same counterexamples, and k-induction assumes the premise at every step. The invariants are
properties of the program of the encoder, so that their sums are state variables too; these
only record the sums of the maps. The proofs on free states already trust Houdini in the same
way. With `property`, the premise is one property instead, which Kind 2 proves (by induction,
since Houdini proved its steps; 0.3 s on the crafted contract) and then uses; a mistake
upstream then only costs time. The test must assume what Houdini proves, not a subset: on
the crafted contract, `total >= 0` is not inductive relative to `sum(d) == total` and
`forall a. d[a] >= 0` alone, which say nothing about `d[null]` (address quantifiers exclude
null); Houdini also proves generated candidates on it. A lane of Kind 2 runs once with all
the time left: the coordinator sends it the end of the Houdini of the proof lane (one small
fact, `{"proved": ...}`), and the lane stops its run (`kind2.run(stop=...)`) and starts one
with the invariants. In one process, Kind 2 does not get all the time left while the
invariants are to come. Tests: `tests/test_kind2_invariants.py`,
`tests/contracts/houdini/assert.sol`.

**Invariant generation** (`invgen.py`). Houdini only selects among candidates, so the tool
generates them from templates over the fields of the contracts: signs (`f >= 0`, `f > 0`,
`∀u. m[u] >= 0`), bounds by the constants of the contracts, positivity relations
(`(f > 0) == (g > 0)`, `f > 0 -> g > 0`, and `f == 0 -> g == 0` for fields without a sign,
e.g. the reserves of amm_real_v3: `supply == 0 -> r0 == 0`), holders (`∀u. !is_EOA(u) -> m[u] == 0`,
`m[null] == 0`; address quantifiers exclude null, so `m[null]` needs its own templates, or
`sum(m) == f` does not bound the entries of a free state), totals (`sum(m) == f`,
`sum(m) <= f`, `∀u. m[u] <= f`), reserves (`sum(m) == balance[C]`, `sum(m) <= balance[C]`
for each contract C: what the users can claim is held by C), definitions (`G -> f == e` and `G && d != 0 -> f * d == e'`
for the assignments `f = e` and `f = e' / d` under the conditions G of the enclosing ifs),
and, for an address field a, an address constant K (null or a contract) and a boolean field
g, `a == K`, `a != K`, `g -> a != K` and `!g -> a != K` (regression owner `P2_true`, for every
n, needs `owner != C`; price-bet `Winnability` needs `player_has_joined -> player != null`),
and, for two address fields a and b, `a != b`, `g -> a != b` and `!g -> a != b` (2026-11-06:
two-donatees `P2_true`, `P4_true`, `P2b_true`, `P3c_true` and signature_error `P5_true`, open
for every n in every run before, need `started -> p1 != p2`, which `join` keeps by requiring
`msg.sender != p1`; with it, each is proved for every n by invariants in under 2 s).
`sum(m)` is a new built-in (also for users): the sum of
m over all addresses, finite (A1). The candidates are written as source text and
type-checked like declared invariants; those false in a reachable state of the fuzzer (2 s
of random transactions) are discarded first (as Daikon does). Kind 2's own generators do
not replace this: they relate pairs of terms of the Lustre program (no sums over the
addresses, no polynomial relations), and on the nonlinear use cases they exceeded the
memory. Results (generated candidates only, the declared invariants ignored): AMM, 123
templates, 31 after the fuzzer, all proved in 10 s; lending, 248 templates, 71 after the
fuzzer, 61 proved in 111 s; in both, the proved ones include every invariant written by
hand for the use case (e.g. `sum(minted) == supply`, and the exchange rate
`sc0 > 0 -> xr0 * sc0 == res0 + ssdebt * idx`).

**Checking a property on a free state.** `C'(s) ⇒ ((∧ constructed) → Φ(φ))(s)` for an arbitrary
state s, where C' is a subset of C. If it holds, φ holds in every reachable state (all of them
satisfy C): the proof is sound, for any C'. The solvers are sensitive to the form of the
query, so the tool tries several forms in turn:
* premises: first the invariants that share state variables with φ, then their transitive
  closure (in the AMM, the invariant on the liquidity shares, connected to the swaps only
  through `supply`, turned a 1 s proof of Swap_reversibility into a timeout; the balance
  lemma over int, in a query over nonlinear reals, keeps z3 from using nlsat);
* the property as a whole, then split into cases, its conjuncts through implications, one
  property each (AMM Slippage: unknown after 60 s as a whole, 54 cases proved in 3 s; the
  swap-pool round trip: proved in 1 s as a whole, its 2 cases unknown together in 20 s).
The invariants are a premise of the property, not Lustre assertions (with assertions, z3
did not prove the swap-pool round trip in 30 s; as a premise, in 1 s). The universal
quantifiers in positive position become inputs of the node (`hoist`): a property is valid
iff it holds for all inputs, and the solver then gets no quantifier (Kind 2 passes them to
it, which keeps z3 from using nlsat: a swap round trip at a concrete state was unknown after
20 s with `∀x`, refuted in 0.5 s with x an input). Files over reals should use
`pragma balance real`, so that the queries are over reals only.

If the check fails, its counterexample s* satisfies C' and violates φ, but may be
unreachable (a counterexample to induction). A BMC search for s* in `(Init, Trans)` then
either finds a trace to s*, which is a counterexample of φ, or not; s* is shown to the
user when the time limit expires, as a hint for stronger invariants. Unreachability of s*
cannot be decided in general.

**Existentials over numbers** (`direct.py`, 2026-10-23). A property with an existential over a
real in positive position (`fuzz.has_witness`; e.g. AMM `Swap_reversibility`, `exists y` the
amount that undoes a swap) was never decided through Kind 2: 29 of the 34 rows without a
verdict in `results/cluster-20261022-2304.csv`, while the same properties with an explicit
witness were proved in seconds. Two causes, both measured on the check of amm_simple_real
`Arbitrage_exists` with 1 user (Kind 2: unknown after 15 s):
* z3 has a complete procedure for quantified nonlinear real arithmetic (nlqsat), but it rejects
  the query ("not NRA"): the encoding puts divisions (`ite(b != 0, a / b, old)`) and if-then-else
  terms of number type under the quantifier, and z3's own rewritings (purify-arith,
  blast-term-ite) do not act under binders;
* Kind 2 asks with `check-sat-assuming`, so z3 uses its incremental solver (quantifier
  instantiation), never nlqsat. The rewritten query, asked this way, still timed out (20 s);
  z3's fallback parameters (`combined_solver.*`) do not apply with assumptions, and with
  push/pop only two of four queries were decided.

So for such properties the check on a free state and the exact check of the fuzzer at a
concrete state also go to z3 directly: the formula of the node property (`Checks.property_goals`
or `concrete_goal`, universal quantifiers hoisted as for Kind 2) is translated into a z3 term
(records become their fields, Lustre functions are inlined), rewritten under each quantifier —
a division a / b becomes a fresh variable d with `b != 0 -> b * d = a`, an if-then-else term
ite(c, x, y) a fresh variable v with `(c -> v = x) && (!c -> v = y)`, both bound at the innermost
quantifier around them (free constants outside) — and its negation is checked once, with
`(check-sat-using (then simplify nlqsat))`, by the z3 binary in the memory scope of the Kind 2
runs. Each fresh variable is determined by its definition (d when b != 0), so the rewriting is an
equivalence if every division is guarded: wherever a / b occurs, a context makes its value
irrelevant when b = 0 (`direct.check_guards`: the condition of an implication or of the branch of an
if-then-else, another conjunct, a disjunct b = 0, implying b != 0). Divisions of contract code are
guarded by def^i; a division written in a property may not be (the type checker only warns), and
then, as with integers, addresses or methods that are not constants, the check is outside the
fragment and goes to Kind 2 as before. Otherwise an unguarded `exists v . x / (y + v) > 0` would
become valid (d free when b = 0).

In the rounds (`_rounds`, task "proof"), for such a property the direct check comes first, for each
premise set, split into cases (as a whole, the AMM checks with the cutoff timed out; split, each
case takes at most 0.5 s); the cases share the budget, and those proved are kept for the next
rounds. The Kind 2 attempts follow. A model of a refuted case gives s* (only the state variables
that occur in the check: the property does not depend on the others, so a reachable state that
agrees with s* on them is a counterexample; no s* if a value is irrational) and the values of the
universal variables, printed with s*. The exact check of the fuzzer also goes to z3 directly, so
that a reachable state where no witness exists is a counterexample.

Scheduling, for these properties (2026-10-24; each change measured on the rows still open):
* the direct attempt of a premise set replaces its two Kind 2 forms, and gets their time (3
  budgets): through Kind 2 none of these checks was decided, and with 1 budget shared by 16 cases
  the refuted case of amm_real_v4 `Sandwich_slippage` was found or not depending on the time of
  the cases before it; the cases also start one later at each round;
* fuzzing gets the share of Kind 2 on the transition system (4 budgets), and Kind 2 1 budget;
* a search of the fuzzer is repeated until its time is over (it gives a few candidates per
  call: amm_simple_real_v3 `Sandwich_slippage` needed 13 exact checks, about 6 in 300 s before);
* the guided search proposes the closest state of each trace without the bounded evaluation as a
  filter (near the s* of amm_real_v4 `Sandwich_slippage`, the filter kept one state in 12 s);
* an exact check by z3 takes at most 5 s, and is not followed by Kind 2 (on amm_real_v4, an
  undecided one took the whole fuzzing budget of a round).

Results on the 29 rows with an existential over a number left unknown by the cluster run (every
n, against 600 s there): with 120 s per property and before these scheduling changes, 19 of the
21 true ones valid and 4 of the 8 false ones refuted; with 300 s and the changes (and the
template `f == 0 -> g == 0`, for amm_real_v3 `Deposit_reversibility`), 28 of 29: all the true
ones valid (most in under 5 s, amm_real `Sandwich_slippage` in 20 s), and the false ones refuted
in 5-240 s, except amm_int `Sandwich_slippage` (integers, outside `direct.py`).

Scheduling for properties with existentials over methods (2026-10-25; lending
`Liquidation_attack_any`, whose programs for Kind 2 are large: free-state checks of 2.6-8.5 MB,
transition systems of 5.6-17 MB). A trace of the rounds showed fuzzing with 3-12 s per round,
while the rest of the time went to encodings and to Kind 2 runs without any answer:
* the programs of the free-state checks are made once per side, not at each attempt (3-11 s
  each, twice per round);
* a run of Kind 2 needs at least `_kind2_floor` = 1 s per MB of its program: below it, it is not
  started (measured: at least 1.5 s per MB for any answer on these programs; runs of 1-3 s gave
  none);
* a candidate of the fuzzer whose exact check is undecided (its encoding takes 10-15 s) is kept,
  with its program, and checked again in the next two rounds (at most 2 such candidates), in at
  most half of the fuzz window of the round (PENDING_SHARE; 2026-11-09): with the whole window,
  a candidate where the property holds but the solvers give up stopped the search for two rounds
  (lending_int_v2 `Liquidation_attack_any`, whose bounded evaluation is `weakened` to its
  premise: states where a gains by `setPrice(1)`, `liquidate`, `setPrice(p1)`; z3 gave up,
  cvc5 needed about 70 s);
* with a program of Kind 2 on the transition system larger than KIND2_LARGE = 4 MB, fuzzing gets
  the share of Kind 2 (4 budgets) and Kind 2 1 budget, as for the checks by z3 directly: Kind 2
  gave no answer on these programs in 60 s; the rows it decided in run E had programs of at most
  0.42 MB.
With these changes, lending_simple_int `Liquidation_attack_any` is refuted in 445 s and 530 s
in two runs (600 s limit); the other 4 false rows are still open (on lending-real, the invariant phase alone takes
about 380 s, and the fuzzer alone needs 140-160 s to find a candidate).

**Random testing** (`fuzz.py`). Kind 2 rarely finds counterexamples through nonlinear
transitions (on the integer AMM, BMC reaches depth 1 in 60 s, and a counterexample needs a
constructor, a deposit and a swap). Random transactions, run by the reference interpreter
(reverted ones left out), give reachable states; the property is evaluated there with bounded
quantifiers (and a sample of the arguments of all procedures). A state where it fails is a
candidate, which Kind 2 checks exactly (the formula at that concrete state, `concrete_check`);
a confirmed candidate is a counterexample, reported with its transactions. For a property with
an existential quantifier over numbers in positive position, the bounded evaluation almost
always misses the witness, so new random states are checked exactly instead. The random
values are chosen half of the time among the numbers of the current state (or their half
or quarter), and the sender, with probability 0.2, among the users stored in address
fields (an owner, an oracle): otherwise the procedures restricted to them almost never
succeed (on the lending protocol, `accrue` was not called, and false candidate invariants
such as `xr0 == 1` survived the filter).
A trace starts with the constructors, in passes over the contracts not yet constructed (in the
order of the source, a few attempts each), a new pass after one that constructed a contract: a
constructor may call a contract declared after it, which reverts until that contract is
constructed. With a single pass, on the lending protocol with an AMM as price oracle (the
constructor of the AMM calls Lending), no trace constructed the AMM, so no state reached the
searches, the completion, the filter of the generated invariants or the numeric witnesses
(2026-12-13; found on these rows; `KINDHML_FUZZ_CTOR_PASSES=0` restores the single pass).
When the first pass constructs every contract, the traces are those of a single pass.
After the constructors, a random transaction that reverts is replaced by a new one, up to 4
times, before its step is given up (`fuzz.RETRIES`; `KINDHML_FUZZ_RETRIES=0` restores the
traces without retries). Most random transactions revert on contracts with many requires: on
the int lending protocol with an AMM, in 600 s of traces, the states with a borrower went from
613 to 7,065, and those satisfying the premise of the liquidation attacks from 0 to 8
(2026-12-14; found on these rows). On the 51 rows of lending-int and amm-int refuted by the
fuzzer (paired runs, 2 cores, 600 s), all 51 were refuted with the retries in 2,633 s, and 45
without them in 6,711 s (6 unknown at 600 s); the lending rows were faster (Liquidation_attack
540-561 s to 104-106 s), the refutations of Swap_additivity took 2-3 times longer (12 s to
26-31 s).
A counterexample to induction s* guides the search (`Fuzzer.guided`): after the constructors,
at each step, of 20 random transactions that do not revert, the one whose state is closest to
s* is taken (with probability 0.2 a random one). The distance is the sum of the differences of
the numbers of s*, plus a constant for each other value that differs. The property is
evaluated as above, only at the states closer to s* than the earlier ones of their trace (the
evaluation takes most of the time). For a property with a witness, the candidate of a trace is
its closest state to s* where the bounded evaluation is false. s* is often unreachable, so the
BMC search for s* (task 3) fails, but reachable states near s* often violate the property. On
lending-simple-int (2 users), the counterexamples to induction of Liquidation_attack and
Liquidation_attack_exists violate the conservation of T0, and 1 random state in 64,776 has
a borrower and an attacker as in the premise of these attacks. The guided search finds a counterexample of
Liquidation_attack within 1 s (20 seeds out of 20; 2.2 s when the property is evaluated at
every state), and one of Liquidation_attack_exists within 8 s for 10 seeds out of 20.
The values of the universal variables of s* (the inputs `q_x_k` of the check, from the model of
z3 or the counterexample of Kind 2, `verify._input_values`) are tried first by the bounded
evaluation of the guided search, for the variables of those names (2026-10-24, `values` of
`Fuzzer.guided`; the evaluation converts them to the type of the quantifier and drops those
that do not fit): the fixed domain of the evaluation misses, e.g., the small amount x of a
counterexample of amm_real_v4 `Sandwich`.

Boundary values (2026-10-25, `fuzz.boundaries`): a numeric parameter x of a procedure takes,
with probability 0.3, the value at the current state of a term t compared with x in the requires
that start the body (`x <= t`, `t >= x`, `x == t`, ...; constants excluded). The requires come
before any assignment, so t has there the value it has at the call. A random amount almost never
equals, e.g., the whole debt `sdebt[msg.sender] * idx` of lending-real repay; with boundary
values, lending-real rows of `Exchange_rate_monotone` are refuted at 600 s: 3 of 4 in one run
(v1-v3, in 22-483 s), 2 in the full run (v1, v3); before, none. The counterexamples repay a
whole debt and then redeem the last credits; the times vary with the random choices.

Weakened evaluation (2026-10-25, `fuzz.weakened`): for a property with an existential over
methods, the bounded evaluation of the existential samples calls of every procedure at each
state, nested up to three times on lending `Liquidation_attack_any`: more than 2 s per state.
When an evaluation takes longer than SLOW_EVALUATION = 2 s, the fuzzer evaluates instead the
formula φ⁻ in which each such existential in positive position is replaced by false. φ⁻ implies
φ (the replaced subformulas are positive), so a state where φ is false is one where φ⁻ is
false: every candidate of φ is a candidate of φ⁻. A candidate is still confirmed by the exact
check of φ, so φ⁻ only adds candidates, which cost exact checks.

**Completion of fuzzer states** (2026-11-05, `extend.py`). Random transactions reach deep
states cheaply but miss narrow ones: lending_int_v2 `Health_non_interference` fails in 1
random state out of about 6,800 (a borrow must leave the borrower healthy at the current
price and unhealthy at price 1), lending_int_v4 in none of 427,000 (a borrower exactly at the
health threshold after an accrual). BMC from Init does not reach them through the nonlinear
transitions. The solver finds narrow values well when the arithmetic is simple, and the
arithmetic becomes simple at a concrete state: the fields that multiply or divide (an
interest index, a price) are then numbers. So, from a reachable state s of the fuzzer, the
solver looks for one more transaction after which φ is false. For each procedure g, sender
u (a user) and choice of the address arguments of g, the query is

    s2 = trans(s, tx(u, g, x)) ∧ ¬s2.revert ∧ ¬φ(s2)

over the next state s2 and the other arguments x (numbers, booleans, the value of a payable
procedure, the block increase). φ(s2) is the property on a free state (`FormulaEncoder.prop`),
encoded once; trans is the transition term of g (`trans_term`). A first form, with the next
state substituted into φ, took 5-20 s to encode per procedure: φ's own modalities were
expanded into 1899 instances, each with a copy of the next state. For each state of the
fuzzer, its values are substituted for s and the formula is simplified; the queries go to z3
through its Python API, in this process: through Kind 2, each took 2-3 s, of which z3 used
0.15-0.5 s (`--smt_trace`); here 14-50 ms.

The translation (`direct.py`, with the values of enumerated types as integers, division as in
SMT-LIB) is not exact, and need not be: a model only proposes a transaction. The reference
interpreter runs it from s, and φ is checked exactly at the new state by the exact check of
the fuzzer; only a confirmed state is a counterexample, reached by the transactions of s and
the proposed one (verdict method `extend`). φ must not use `old`, `lastReverted` or
`block.number` outside its modalities (`extend.applicable`): they would denote the added
transaction.

The states, from two sources that alternate state by state, the closest states first:
* if the free-state check gave a counterexample to induction s*, the closest state to s* of
  each random trace walking towards it (as `Fuzzer._guided`), with a distance relative to the
  values of s* (`extend.distance`: each difference divided by max(1, |value|)). The absolute
  distance of `fuzz.distance` let one large value decide: s* of lending_int_v4
  `Health_non_interference` has xr0 = 1 where the reachable states have 1000. Prototype, 2
  users, 4 seeds: lending_int_v4 in 6-39 s with the relative distance, 97 s (1 seed) with the
  absolute one, against 86 s, 111 s and twice nothing in 600 s with keys only;
  lending_int_v2 in 13-148 s against 32-40 s. Only the properties whose free-state check
  fails have an s* (not those with existentials over methods, checked through witnesses);
* the states of random traces whose abstract key has fewer than `per_key` states taken. The
  key of a state has, for each entry of the fields (and balances) read by φ, its sign (its
  value, for addresses and booleans) and whether it differs from its value just after the
  constructors. On lending_int_v4, the states with a debt, collateral and an accrued index
  come early, without naming these fields; without the keys (each new projection on these
  fields), no counterexample in 300 s. The keys are finitely many (302 on that row with 2
  users, all seen in 600 s, after which the completion had no state left): `per_key` starts
  at 1 and is doubled when a batch finds no state.
Prototype, 2 users, the queries alone after the invariants (server): lending_int_v2
`Health_non_interference` in 39 s, _v4 in 300 s (unknown after 1 h before), _v4
`Liquidation_defence` in 155 s (unknown after 1 h), lending_simple_int `Liquidation_attack_any`
in 416 s (unknown at 600 s in the runs of 2026-11-02); no model for the true rows tried.

In the rounds (`_rounds`): on nonlinear contracts (on linear ones, BMC towards the
counterexample to induction finds the narrow states), on the sides without ghost sums, the
completion is a task of its own, "extend", after "fuzz", with 1 budget per round; a state
not finished goes on at the next round. A proposal found with less than 1 s left in the
task is kept with the undecided candidates of the fuzzer, which the fuzz task of the next
round checks first. QUERY_SECONDS = 2 s per query (11 of
about 60,000 were undecided in 2 s); SELECT_SECONDS = 2 s for a batch of random traces (the
fuzzer makes thousands of states per second, and a state costs about 0.5 s of queries). These
values are provisional. KINDHML_COMPLETION=0 turns the completion off.

In the tool (2026-11-05, the 18 lending rows open at 600 s; server, 600 s, 6 shards): 8
refuted, all as the ground truth, 5 of them by `extend` (lending_real, _v2, _v3, _v4
`Exchange_rate_monotone` in 194-213 s; lending_real_v2 `Health_non_interference` in 417 s).
The lending_int rows refuted by the prototype stayed open: on lending_int_v2
`Health_non_interference`, the completion got 14 s with 2 users (79 states), 14 s with 3,
6.5 s with 4 and 4.5 s with 5, while Kind 2 on the transition system took 323 s without an
answer (the prototype found the counterexample after 62 states, 39 s).

So (2026-11-05, with the user), on nonlinear contracts, once a run of Kind 2 on the transition
system has ended without a verdict, the task gets 1 budget per round and fuzzing KIND2_SHARE
budgets (then with the completion; since 2026-11-06 the completion has 1 budget of its own,
below), as for large programs and direct checks (`_rounds`,
`kind2_failed`); a run that decides is not affected, and linear contracts are unchanged. In
the last full run (2026-11-02) this task decided 5 rows (price-bet 3, vault 1,
lending-simple-real 1). A completion on fewer sides (the smallest number of users only) was
considered and rejected: a property may hold with few users and fail only with more.
With this share and the states closest to s*, on the same 18 rows (600 s, 6 shards): 12
refuted (8 before), none lost; lending_int_v2 and _v4 `Health_non_interference` in 199 s and
196 s, lending_int_v4 `Liquidation_defence` in 554 s (all `extend`), lending_int_v3
`Liquidation_defence` in 224 s (`fuzz`).

The cost of the completion (2026-11-06). In the full runs of 2026-11-05 (398 tasks, 600 s),
with and without the completion: 7 rows more with it, 3 `Liquidation_attack_any` rows less,
and about 12 rows refuted by the fuzzer 2-9 times slower. Run again on these rows, with and
without it under the same load, the slowdowns came back: they were not noise. Two causes,
found by traces of the rounds:
* the batches of closest states (40-70 states, about 0.4 s of queries each) took all the
  windows of the first rounds (2-3 s each), and no state by key was completed: lending_int_v4
  `Deposit_reversibility`, refuted by the keys alone in 14 s, waited for the fuzzer (155 s).
  The two sources now alternate state by state, the closest states first: on lending_int_v3
  `Net_worth_preserved`, the first closest state gives the counterexample with 7 queries
  (33 s); with a state by key first, it waited for a later round (215 s);
* the completion took half of the time of the fuzz task, so a counterexample that the fuzzer
  finds in a window of a given length came one round later. The completion is now a task of
  its own, with 1 budget.
On 34 lending rows (the slowed rows, the rows decided by the completion and the open ones;
600 s, 3 shards, 3 runs at once), before and after both changes: 28 and 29 rows decided,
none wrong; 4944 s and 2440 s over the 26 rows decided by all the runs (lending_int_v2
`Liquidation_attack` 162 to 26 s, lending_simple_int_v2 `Health_non_interference` 431 to 67
s). New: lending_real, _v3 and lending_simple_int_v4 `Liquidation_attack_any` (338-538 s);
lost: lending_int_v4 `Health_non_interference` and `Liquidation_defence` (199 s and 588 s
before). Alone, the new code refutes `Health_non_interference` in 221 s, in its second window
with 2 users, after 9 states of each source (195 s with the completion inside the fuzz
task); in the runs, with 8 processes on 8 cores, these states presumably did not fit in that
window (not traced). With KIND2_SHARE budgets for the completion too (as for the fuzzer, once
Kind 2 has failed): 29 rows, 2531 s; with 1 budget, the rule of the share is unchanged. In
the full run (473 tasks, 600 s, 4 shards, against 2026-11-05): the same 3 rows more and 2
less, no wrong verdict, 8262 s against 5094 s over the 383 rows decided by both.

Reproducibility (2026-10-29). The seeds are fixed (`Fuzzer` "kindhml", `chains.Search` "c1"),
but one generator per fuzzer was shared by the guided search, the unguided search and the
samples of the bounded evaluation, each cut by time budgets and alarms: after the first cut,
the traces of two runs differed. Now each trace of the fuzzer has a generator of its own,
seeded by (seed, stream, index), where the stream is the search and the property
(`candidates:P`, `guided:P`, `states:P`, `invariants`), and each bounded evaluation one seeded
by its trace and its index in the trace (`Fuzzer._start`); the scores of the k-th state of
`chains.Search` use a generator seeded by k. The i-th trace of a stream is then the same in
every run and in every process (the command line checks the properties of a file in one
process): two runs differ only in how far each stream goes, in the switches to φ⁻, and in
what the solvers decide within their time limits (Kind 2 runs its engines in parallel). In two
runs at once of the 53 rows refuted by fuzzing (600 s, 4 shards each), the counterexamples were
the same in 43 of the 48 rows refuted by both; 3 of the other 5 were found with another number
of users: the sides of `_drive_any` take turns by time, and the first counterexample wins. The
entry points run with PYTHONHASHSEED=0 (`kindhml.fix_hash_seed`), a safeguard: with the
seeds 1 and 2, the Lustre programs of all 370 properties, the candidate invariants and the
traces were the same. The filter of the generated invariants (`invgen.generate`) is still
bounded by time (2 s): on 11 of the 53 files, candidates were still removed after 2 s, so
the candidates of Houdini depend on the speed of the machine.

**Portfolio** (default; `--strategy kind2` gives the previous behaviour). The tool does not
give up: it runs rounds of the tasks below, one Kind 2 job at a time, each with the round's
budget (4 s, doubled at each round), until a task gives a verdict or the time limit expires
(time limit 0: no limit). Task 5 gets 4 budgets per round. With a time limit, on contracts
with linear arithmetic it gets all the time left (a Kind 2 run restarts from scratch, and on
the regressions the other tasks succeed in seconds or not at all); on nonlinear contracts (a
product of two variables, a division by a variable) the rounds go on.
1. Houdini on the invariants (once per file; shared by its properties).
2. The property on a free state under the proved invariants, in the forms above (z3 with 3/4 of
   the budget, then cvc5: z3 decides nonlinear real queries with nlsat, and Kind 2 cannot
   read cvc5's models of such queries).
3. The BMC search for s*, once 2 has found it.
4. Random testing, with exact confirmation: first guided by s*, once 2 has found it, then
   unguided.
   4b. On nonlinear contracts, the completion of states of the fuzzer by the solver ("Completion
   of fuzzer states" above), with 1 budget.
5. Kind 2 on the transition system (as before; with BMC and k-induction only, after the
   memory limit of a run killed a solver: the invariant generators and IC3 run in parallel
   and each has its own solver, which exceeds the memory on nonlinear problems);
   with `--kind2_invariants`, with the invariants of Houdini once it has ended, see above).

Verdicts say how they were found: `inductive` (an invariant proved by Houdini),
`invariants` (task 2), `reach` (task 3), `fuzz` (task 4), `extend` (task 4b, a state of the
fuzzer completed by the solver), `kind2-<ENGINE>` (task 5, with the
engine of Kind 2 that found the verdict, in Kind 2's abbreviation: `kind2-BMC`, `kind2-IND`,
`kind2-IND2`, `kind2-IC3IA`, `kind2-IC3QE`; `kind2` if Kind 2 does not name it).

**Several cores** (2026-11-06; `parallel.py`, `cpu.py`; `--cores N`, by default every
available CPU but one, `--cores 0` the earlier unpinned behaviour; `verify(..., cores=N)`).
The shares of a round (Kind 2's share, the budget of the completion, the turns of the witness
side) all divide one core. With N >= 2 cores, the sides of a check run in parallel: the
process of the check (the coordinator) forks one worker per side after the invariant phase
(the workers inherit `context`) and applies the same combiner as the serial drivers
(`_CombinedCombiner`, `_AnyCombiner`; on 1000 random scripts, the same outcomes and the same
sides as the drivers before them, `tests/test_combiner.py`). Each worker is pinned to its own
CPUs among the N of the check, and Kind 2 and its solvers inherit them: with its engines in
parallel, Kind 2 would otherwise take the CPUs of the other sides. With more sides than CPUs,
a worker runs several sides in turn; a free CPU starts the exact side with one more user
early, one at a time (`spare_side`). A side that raises, or whose worker dies, ends with
status error, and the other sides go on (serially, the check failed). The command lines pin
the whole run to its N CPUs (`os.sched_setaffinity`), so that the number of cores is the
number used. With `--smt_trace`, the workers trace their calls too: each call keeps its raw
material (Kind 2's output directory) under a name with its process id, also when its worker is
stopped, and the files are written after the task (`smt_trace.py`).

Processes: the solver runs of a check are systemd scopes named after the root process of the
check, in its slice `kindhml-<root>.slice`, which `kill_runs` and `stop_slice` stop as a
whole; a worker dies with the coordinator (PR_SET_PDEATHSIG), and is stopped by SIGTERM (its
Kind 2 runs stop in their `finally`), then SIGKILL; `_cleanup` kills a recorded pid only if
it still belongs to its run (pids are reused), and joins its watcher thread (no fork with
other threads alive). Forks were checked for the in-process z3 of the completion (a timeout of
1 s still stops a query in a forked process) and for SIGALRM in the fuzzer. A SIGTERM handled
during a finalizer (the `__del__` of a z3 object) raises a SystemExit that Python discards; the
worker went on until SIGKILL, 5 s later, and the coordinator, which stopped workers one at a
time, read no message meanwhile (2026-11-08: amm_simple_real `Swap_reversibility` 0.2 s
serially, 5.6 s with 8 cores, 0.4 s after the fix). `kind2._unraisable` (sys.unraisablehook)
now sends the signal again from a 50 ms timer thread, so that it is handled after the
finalizer; the workers stopped together (the lanes of a side, all at a verdict) share one
GRACE (`Coordinator._terminate_all`).

Lanes. With more CPUs than sides, a side is split into lanes, each in a worker of its own
(`_Side.lanes`, split off in this order): Kind 2 (in its own worker it gets all the time
left: one run, no restarts), the proofs (Houdini, the checks on a free state, BMC towards
s*), the fuzzer, the completion. A lane is `_rounds` with a `_Lane`: it runs its own tasks
and ends when none of them can decide. The proof lane publishes s* (its users, the guide of
the fuzzer, the values of the universal variables) and Kind 2's lane the end of the searches
(a proof with fewer users, parameterized mode); the coordinator relays these facts to the
other lanes of the side, the fuzzer lane cuts its window short when one arrives, and the
completion lane checks its own late proposals (the fuzz task checks them in a whole side). A
decided lane gives the outcome of its side; lanes without a verdict merge into Kind 2's
outcome (with what it proved), with the proof lane's counterexample to induction. The CPUs
left after the lanes start a side with more users early, then go to the workers that run
Kind 2, whose engines run in parallel.

CPUs lent to Kind 2 (2026-11-08). The CPUs of the workers that end go first to a side that is
due (`next_side`, `spare_side`); the others are lent to the live workers that run Kind 2: the
worker, its Kind 2 runs and their solvers, each with all its threads, are pinned again
(`cpu.pin_tree`; new processes inherit the affinity of their parent), and the CPUs are taken
back when a side becomes due (`Coordinator._lend`, `_reclaim`). On vault_v3
`Two_steps_drainability`, P proved n >= 5 at 20 s, and the exact sides with 3 and 4 users
then ran Kind 2 on one CPU each until 208 s, with 6 CPUs idle. With the CPUs lent, on the 11
rows slower with 8 cores than in the serial run of 2026-11-06 (8 cores, one task at a time):
vault_v3 and vault `Two_steps_drainability` 204 -> 59 s and 208 -> 66 s (unpinned, serially:
78 s and 124 s); the 11 rows 744 -> 474 s; the others within 0.2 s, except amm_real
`Sandwich_slippage`, 8.7 -> 26.1 s, whose proof by P comes at 8 s or at about 25 s from run to
run (25.2 s in the full run with 8 cores, 24.8 s unpinned).

The other rows slower with 8 cores than in the serial full run of 2026-11-06 are not slower
for the code: run alone (`--tasks`), the code of that run (ed69f6a) takes 94 s on
lending_simple_real `Liquidation_attack` (8.5 s in that run), 205 s on lending_simple_real_v2
`Health_non_interference` (32.6 s) and 35 s on amm_real_v5 `Sandwich_slippage` (2.3 s), as
the current code does: in a full run, the properties before them in their file extend the
Houdini of the file (`houdini_progress` in `context`), which they continue.

CPU time (results.csv `cpu`): the CPU time of the Python processes of the check (each its
own, RUSAGE_SELF; the workers report theirs) plus that of its solver runs (`cpu_solvers`: the
cpu.stat of the slice, which also counts the solvers Kind 2 leaves behind). `os.wait4` alone
misses most of it, since Kind 2 does not wait for its solvers: on a row with a wall time of
6.1 s, the slice counted 8.3 s of solvers, `os.wait4` 2.8 s in all.

On the regressions and test contracts (30 s per property), 82 properties out of 89 match; 28 are
decided by free-state checks (0.4–2.6 s each). Two properties at the edge of the time limit with
Kind 2 alone (about 27 s) are now unknown: `two-donatees` P5 and `calls`
Report_sees_balance_after_transfer.

## 5. Real variables

Fields, mapping values, parameters and quantified variables may have type `real`. With
`pragma balance real;` at the start of a file, `balance`, `msg.value`, transfer amounts and
the values of calls and modalities are real too (`Program.balance_type`); the block number
and its increase stay int. The encoding is the paper's, over real instead of integer terms.

Kind 2 (v2.3.0) differs from the integer case in the following points, each checked by an
experiment.

* **No mixing.** Lustre does not convert between int and real: `x + 1` with `x : real` is a
  type error, and literals must be written `1.0`. The type checker therefore inserts
  `ToReal` (printed `real(e)`) wherever an int is used as a real, turns int literals into
  real ones, and marks the arithmetic on reals (`BinOp.real`). There is no conversion from
  real to int (Kind 2's `int(x)` is the floor, e.g. `int(-1.5) = -2`).
* **Division.** `/` on reals is the division of reals, `div` (Euclidean) on ints; `%` is not
  defined on reals. As for `div`, `x / 0.0` is an unspecified value in SMT-LIB (Kind 2
  finds `1.0/0.0 ≠ 2.0/0.0`), so the guards def^i(s) also cover real divisions, with the
  zero `0.0`. `r = n / 2` with `n : int` is the integer division, converted; the type
  checker warns about it.
* **Solvers.** On quantified real properties the solvers are complementary: z3 does not
  prove `∃x : real. x > r ∧ x < r + 1` (true up to 0 steps), which cvc5 proves; cvc5 does
  not prove some properties that z3 proves (`Ltree.fold` in the inductive step, as for
  ints). The default strategy (cvc5, then z3) covers both (e.g. `real_balances.sol`
  Small_payment is proved by z3 after cvc5's half of the budget). Nonlinear real
  arithmetic works with k-induction; cvc5's IC3 fails on it, as on nonlinear integers.
* **Counterexamples.** In JSON, Kind 2 writes a real as `{"num": n, "den": d}`; the
  formatter prints `n/d`.

## 7. Parameterized mode: cutoffs on the number of users (`cutoff.py`, `--users_mode`)

A verdict obtained with n users says nothing, in general, about other numbers of users.
This section shows that no cutoff exists for the problem as a whole (Prop. 7.1), and that
each check on free values of Sect. 6 has a cutoff, computed syntactically, when it lies in a
fragment (Thm. 7.3). Sums over the addresses are outside the fragment; they are replaced by
state variables, which keeps the checks sound (Lemma 7.4). Counterexamples found with few
users extend to more users under a syntactic condition (Lemma 7.5). The parameterized mode
uses these results (Sect. 7.5); the combined mode, the default, runs it together with the
checks with n users, and the tool can also check a property for every number of users
(Sect. 7.6).

**Setting.** For n ≥ 1, S_n is the system with the addresses A_n = F ∪ U_n, where
F = {null, C_1, ..., C_m} (null and the contracts) and U_n = {u1, ..., un}. Addresses are
compared only with `==` and `!=` (type checker), and neither contracts nor properties can name a
user. The only constructs that range over all addresses are the quantifiers of formulas and
`sum(m)`.

### 7.1 No cutoff for the reachable states

**Proposition 7.1.** No computable function c(P, φ) has the following property: for every
contract P and property φ, if φ holds in the reachable states of S_n for every n ≤ c(P, φ), then
φ holds in the reachable states of S_n for every n.

*Proof.* Let M be a deterministic two-counter machine. The contract P_M has integer fields
pc, r1, r2, steps, T, count, a boolean field halted and a map registered. Its procedure
`step()` runs one instruction of M unless halted, increments steps, and sets halted and
T := steps when M halts; `register()` requires `!registered[msg.sender]`, sets it, and
increments count. Let φ = `!(halted && count >= T)`. In the reachable states of S_n, count
takes exactly the values 0, ..., n; so φ fails in S_n iff M halts, after T steps, and T ≤ n. If c were computable,
M would halt iff T ≤ c(P_M, φ), which is decidable by running M for c(P_M, φ) steps. This
contradicts the undecidability of the halting problem for two-counter machines. ∎

The obstacle is an integer field that counts users; the formula has no quantifier. The
file `tests/contracts/parameterized/registry.sol` shows it on a small scale: `count <= 2` is
proved with 2 users (from the invariant `sum(registered) == count`), and refuted with 3.

### 7.2 Checks as first-order formulas

A check of Sect. 6 (a step of Houdini, or a property on a free state) is a verification
condition χ = P ⇒ Q: P the premises, Q a property or the candidates after a call. We read χ in
many-sorted first-order logic with a sort Addr, whose constants are null and the contracts;
a map is a function symbol from Addr to numbers or booleans, a field is a constant, and the
free state and the transaction are free symbols. χ is *valid with n users* if it holds in
every structure whose Addr part is A_n. The Lustre program of the check with n users
expresses exactly this; in particular the expansion of address quantifiers over A_n is
exact. This is an assumption on the encoder, like the correctness of the whole encoding.

χ is in the *fragment* if
* (F1) no map has address values;
* (F2) `sum` does not occur;
* (F3) in ¬χ, no address existential lies in the scope of a universal quantifier, unless the
  latter ranges over a finite domain independent of n (methods, booleans).

Let k(χ) be the number of address fields, plus the number of address existentials of ¬χ,
where an existential under a universal over a finite domain D counts |D| times, and the
existentials of the two sides of a disjunction of ¬χ count only for the larger side (their
witnesses can be shared). `Scanner.skolems` computes it in one pass over the formulas.

**Lemma 7.2 (substructure).** Let χ be in the fragment and k = k(χ). If χ is not valid with
n users, then it is not valid with n' users, for every n' with max(1, k) ≤ n' ≤ n.

*Proof.* Let M be a structure with n users in which ¬χ holds. By (F3), Skolemization turns
¬χ into a universal sentence ∀ȳ ψ, with ψ quantifier-free, at most k address constants (the
address fields and the Skolem constants of the address existentials), and Skolem functions
with values in the other sorts. Let D consist of F, the values of these constants (at most
k users), and further users of M up to n' users in total. By (F1), every function symbol
with values in Addr is a constant, whose value is in D. So the restriction M' of M to D
(the other sorts unchanged) is a substructure of M, and M' ⊨ ∀ȳ ψ, since universal
sentences hold in substructures. M' keeps null and the contracts, and `is_EOA` holds exactly
outside F; so M' is a structure with n' users in which ¬χ holds. ∎

**Theorem 7.3 (cutoff).** Let χ be in the fragment, and c ≥ max(1, k(χ)). If χ is valid
with c users, then it is valid with every n ≥ c users.

*Proof.* Lemma 7.2 with n' = c, by contraposition. ∎

Validity with c users does not imply validity with fewer users. The parameterized mode only
makes claims for n ≥ c.

### 7.3 Sums as state variables

**Lemma 7.4.** Let χ# be χ in which each `sum(m)` is a state variable σ_m (`ghost_sums`):
free in the free state; σ_m := σ_m − m[k] + v at each assignment `m[k] = v` (a transfer
keeps σ_balance); 0 for an unconstructed contract; the sum of the initial balances in the
initial states. For each map m whose entries are all nonnegative by the premises
(`forall u. m[u] >= 0` and `m[null] >= 0`, also as conjuncts of the premises, or the balance
lemma), the premises of χ# also contain the set E_m of the universal formulas
∀ a_1 … a_k distinct. m[a_1] + … + m[a_k] ≤ σ_m, for k ≥ 1 (`Checks.sum_axioms`, with the
guard on construction of the candidates). With d addresses and nonnegative entries, E_m is
equivalent to the single formula Σ_a m[a] ≤ σ_m over the d addresses, which the tool emits.
If χ# is valid with n users, then χ is valid with n users.

*Proof.* An instance of χ with n users is an instance of χ# with σ_m := Σ_a m[a]. The
updates keep σ_m equal to the sum of the entries, at every level of a call (by induction on
the levels; a revert restores both). The added premises hold when the entries are
nonnegative, which the premises of the instance give: a sum of entries at distinct addresses
is at most the sum of all of them. ∎

χ# satisfies (F2), and the added premises are universal, so they hold in every substructure
and do not change k. They matter:
* with the invariant `sum(funds) <= balance[Bank]` (declared, or generated as a reserve,
  Sect. 6), bank `Liquidity` is proved for every n ≥ 2; without them, nothing relates σ_funds
  to the entries, and the counterexample to induction has `funds[u2] = 3 > balance[Bank] = 1`;
* the bounds of single entries and of pairs of entries (k ≤ 2, the first version) are too
  weak: the step of `redeem` of the AMM shares (`tests/contracts/parameterized/shares.sol`,
  amm-real `Shares`, `forall u v . u != v -> minted[u] + minted[v] <= supply`) needs 3 users,
  and with k ≤ 2 its counterexample to induction has `minted[u] = 2` for three users and
  σ_minted = supply = 4. On amm-real and amm-int (5 users), Houdini then dropped the declared
  invariants Nonnegative and Shares, and LP_exit was unknown.

When Houdini replays the counterexample of a step with the reference interpreter
(`Checks.refuted_after`), a sum of the free state is σ_m, not the sum of the visible entries:
the interpreter keeps the difference (`State.sum_offsets`), which a call does not change. Before
this, the replay could refute a true candidate such as `sum(minted) == supply`.

**Witness premises.** Let F = {null, C_1, ..., C_m}, and, for a map m with a state variable
σ_m, let W_m be σ_m ≠ Σ_{a ∈ F} m[a] → ∃u ∉ F. m[u] ≠ 0: if the entries at null and at the
contracts do not add up to σ_m, a user has a nonzero entry (`Checks.witness_axioms`).
* Lemma 7.4 also holds when the premises of χ# contain W_m: in the instance with
  σ_m := Σ_a m[a], if every user has entry 0, then σ_m is the sum of the entries at F.
* In ¬χ#, W_m reads σ_m = Σ_F m ∨ ∃u. (u ∉ F ∧ m[u] ≠ 0): one address existential, under
  no universal. So χ# stays in the fragment, and k grows by 1 for each W_m.
* If sum(m) occurs neither in the contracts, nor in the property, nor in the premises, W_m
  adds nothing: in a counterexample of the check without it, σ_m can be replaced by the sum
  of the entries at the addresses of the check, which satisfies W_m and E_m and changes
  nothing else (`Checks.witness_maps`).

They matter: in `contracts/regression/pool.sol`, `Someone_deposited`
(`total == 0 || exists a . deposit[a] > 0`, with the invariant `sum(deposit) == total`) holds
for every n. Without W_deposit, its check has the counterexample to induction where every
entry of the system is 0 and σ_deposit = total = 1: the depositor is a user outside the
system. Since each W_m adds a user, the tool assumes them only in the checks of the
properties, and only within the cutoff (Sect. 7.5). With the W_m of all the sums in every
check of a property, the cutoffs of 110 of the 277 benchmark properties with a cutoff would
grow (lending: from 4–6 to 7–11 users).

### 7.4 Counterexamples

**Lemma 7.5 (added users).** Suppose that a trace of S_c reaches a state where all contracts
are constructed and φ is false, and that no address variable of φ is universal in ¬φ
(address quantifiers, and the address parameters of `args` variables and of `h()`;
`Scanner.dual`). Then φ is false in a reachable state of S_n for every n ≥ c.

*Proof.* Consider the trace of S_n with the same transactions, in which u_{c+1}, ..., u_n
have initial balance 0 and send nothing. Each transaction reads and writes map entries only
at addresses of A_c, so each state of the new trace extends the corresponding state of the
old one with default values at the new users, and every sum is unchanged. Put ¬φ in negation
normal form: its address quantifiers are existential. By induction on ¬φ, a subformula true
in a state of S_c is true in its extension (for a modality, the transition from the
extension is the extension of the transition). ∎

For a property such as `exists a : address . ...` (price-bet `Winnability`), the new users
must also fail, and Lemma 7.5 does not apply. They fail if the trace leaves enough users
in the same situation. In a state s, a user u is *idle for* a balance b if every map entry
at u has its default value, `balance[u] = b`, and no address field of s holds u. For a
formula χ in negation normal form, need(χ) is the largest number, over the branches of χ,
of the address variables bound on the branch up to and including the last universal one
(0 if there is none); the address parameters of `args` variables and of `h()` count as
address variables. `Scanner.idle_needed(φ)` computes need(¬φ), which is 0 in the case of
Lemma 7.5.

**Lemma 7.6 (idle users).** Suppose that a trace of S_m reaches a state s where all
contracts are constructed and φ is false, and that s has at least need(¬φ) users idle for
the same balance b, with b = 0 if `sum(balance)` occurs in the contracts or in φ. Then φ is
false in a reachable state of S_n for every n ≥ m.

*Proof.* As in Lemma 7.5, the trace of S_n in which u_{m+1}, ..., u_n have initial balance
b and send nothing reaches a state s⁺ that extends s, and every new user is idle for b in
it; the sums are unchanged (the new entries are 0, and b = 0 if `sum(balance)` matters).
Two facts are used.

(a) Symmetry. Let π be a permutation of the users. The transition function commutes with
π (contracts and properties name no user, and compare addresses only with `==` and `!=`), so a
formula holds in a sequence of states (a state and its ancestors, which `old` reads) under
an assignment ν iff it holds in their images under π ∘ ν. If π exchanges two users that are
idle for b in every state of the sequence, and fixes the values of ν, then it maps each
state to itself; so the formula holds under ν iff it holds under π ∘ ν.

(b) Untouched users. A transaction whose sender and arguments are terms over the values of
ν, the constants and the fields reads and writes map entries and balances only at such
addresses, and assigns to the address fields only such addresses. So a user that is idle
and not a value of ν remains idle in the next state; so do the new users.

Let J be the users of s idle for b. By induction on a formula ψ in negation normal form (a
modality is self-dual, since the transition function is deterministic; ¬Φ(φ) has such a
form): if ψ holds, under an assignment ν into A_m, in a sequence of states of S_m that
starts at s and follows transactions over the values of ν, and at least need(ψ) users of J
are not values of ν, then ψ holds in the extended sequence under ν. Atoms take the same
values in both (their terms denote addresses of A_m; the sums are equal). The connectives,
the quantifiers over numbers, methods and booleans, and the modalities (by (b)) follow by
induction. For ∃x. ψ', the witness in A_m serves: it removes at most one user of J, and
need(∃x. ψ') = need(ψ') + 1 when need(ψ') > 0. For ∀x. ψ', a value in A_m is handled by
induction; for a new user a, take a user a' of J that is not a value of ν (there is one,
since need(∀x. ψ') ≥ 1): by (a), with π exchanging a and a', ψ' holds in the extended
sequence under ν[x ↦ a] iff it holds under ν[x ↦ a'], which follows by induction. Applied to
¬Φ(φ) at s, with ν empty, this gives ¬Φ(φ) at s⁺. ∎

BMC and the fuzzer give arbitrary initial balances to the users, so the idle users of a
counterexample often have different balances (price-bet_v4 `Liquidity`: 0, 47482 and
22317). The users outside the trace (neither a sender, nor a called address, nor an
argument of its transactions; the address fields, which start at null, only receive such
users) are neither read nor written by its transactions, unless the contracts use
`sum(balance)`. Setting their initial balances to 0 therefore gives a trace of S_m whose
final state is the old one with their balances 0. The tool checks exactly that φ is false
there (`concrete_check`), and then applies Lemma 7.6 with b = 0.

### 7.5 The parameterized mode

Each check uses its own number of users, the least one for which Thm. 7.3 applies to it.
Checks with different numbers of users combine as follows.

**Proposition 7.7.** Let C be the final set of Houdini, and suppose that the step of each
procedure f for C is valid with k_f ≥ max(1, k(χ#_f)) users. Let the check of a property φ on a
free state, with premises C' ⊆ C, be valid with u ≥ max(1, k(χ#_φ)) users. Then φ holds in
the reachable states of S_n for every n ≥ max(c_H, u), where c_H = max_f k_f.

*Proof.* Let n ≥ max(c_H, u). By Thm. 7.3 and Lemma 7.4, each step is valid with n users,
so C is inductive in S_n; it holds in the initial states (no contract is constructed), so
it holds in every reachable state. The check of φ is valid with n users for the same
reasons; so every reachable state, which satisfies C', satisfies φ. ∎

A proof on the transition system with N users (Kind 2) transfers to fewer users only.

**Corollary 7.8.** Suppose that need(¬φ) = 0, and that φ holds in the reachable states of
S_N where all contracts are constructed. Then the same holds in S_m for every m with
1 ≤ m ≤ N.

*Proof.* A reachable state of S_m where all contracts are constructed and φ is false gives
one in S_N, by Lemma 7.5 with c = m and n = N. ∎

With `--parameterized` (strategy portfolio), for n users asked for:
* `Checks.cutoff` bounds the counts from above, with all the templates of the invariant
  generator and the declared invariants as candidates: Houdini and the choice of premises
  only remove candidates, which does not increase k (premises add their counts, and the
  candidates after a call count for the largest one). A property is checked in parameterized
  mode if the steps and the property are in the fragment and N = max(c_H, c_R) ≤ n, with these
  bounds c_H (steps) and c_R (property); otherwise it is checked as without the option. The
  verdict says which. The counts are computed for every property of the file, the lemmas
  and the invariants included, since any of them can be checked by name; a property without
  a count has no cutoff. With `--no_user_invariants`, the declared invariants are properties,
  not candidates: they are still in the program of the encoder, so their sums have state
  variables;
* each step of Houdini uses the cutoff of the step for the current candidates
  (`Checks.step_count`); when Houdini ends, the invariants hold for every n' ≥ c_H, the
  largest of the cutoffs of the final steps (`_Invariants.users`);
* the check of the property uses the cutoff of its premises (`Checks.property_count`), possibly
  fewer users than Houdini; a proof (`inductive` or `invariants`) holds for every
  n' ≥ max(c_H, u) (Prop. 7.7), and the verdict gives both numbers. After the checks without
  them, the check is also tried with the witness premises of its sums (Sect. 7.3), if its
  cutoff u, one more user for each of them, is at most N: so max(c_H, u) ≤ N still holds, and
  no cutoff changes;
* the searches for counterexamples are sound with any number of users; the search for the
  counterexample to induction uses the users of the check that produced it, fuzzing and
  Kind 2 use N users. A counterexample with m users holds for every n' ≥ m if Lemma 7.5 or
  Lemma 7.6 applies (`idle_users` counts the idle users of its final state: the fuzzer's
  state, the counterexample of the search, requested with its values, or that of a run of
  BMC after Kind 2, without the lemmas, so that Kind 2 stops at the counterexample), after
  setting to 0 the balances of the users outside the trace if needed. These confirmations
  get CONFIRM_SECONDS (10 s) each, also after the time limit of the property. Otherwise the
  counterexample holds for m users only; if m < n, the other searches go on, and the
  outcome is unknown if none decides;
* a proof by Kind 2 on the transition system with m users holds for m users (its
  invariants, IC3 and k-induction are about m users), and for every n' ≤ m if
  need(¬φ) = 0 (Cor. 7.8). Kind 2 starts with N users; after a proof with m < n users, it
  goes on with m + 1 users, up to n. Meanwhile the outcome is unknown, "true up to m users"
  (ground truth `OK-up to m users`), like "true up to k steps" for BMC; if need(¬φ) > 0,
  "true for N to m users". The scope gives what the run with m + 1 users reached ("true up
  to k steps", or "no verdict"). A proof with n users gives the verdict valid; a
  counterexample with m + 1 users is handled as above (it extends to n if Lemma 7.5 or
  7.6 applies). After the first proof, the other searches for counterexamples stop: one
  with m' ≤ m users that extends to every n' ≥ m' would extend to m. The check of the property
  on a free state goes on while it is open (it may prove φ for every n' ≥ max(c_H, u)).

For the step of procedure f, k(χ#) is the number of address fields, plus 1 for the sender,
plus the address parameters of f, plus the largest number of address universals of a
candidate (1 for the templates of Sect. 6), plus the address existentials of the declared
invariants (as premises). For a property, it is the number of address fields, plus the address
universals of the property, plus the latter term. An `args` variable counts the address
parameters of the procedures of the called contract other than the constructor (a method
variable does not denote a constructor, and the other parameters do not affect the call).
On bank, c_H = 2, and the properties need 1 or 2 users; on vault, the steps need 4 or 5 users
and the properties 3 and 8.

*Limits.* (1) Counterexamples are searched for with few users; one that needs more users
is not found (registry `At_most_two` is unknown for every n). A BMC of depth d would need up
to d(1 + p) + w users (p address parameters, w witnesses). (2) Properties such as additivity
P1_true, `forall c1 c2 . exists c3 v12 v3 . forall addr ...`, are outside (F3). (3) With
c = n, ghost sums are weaker than exact sums with n users, so a proof for exactly n users
can be lost (registry `At_most_two` with n = 2). (4) The witness premises are assumed only
within the cutoff, and not in the steps of Houdini.

*Results* (10 s per property; PROGRESS.md, 2026-10-14). On the 46 properties of seven regression
files, the time is 62–71 s for n = 2, 3, 4 and 100 (normal mode: 71–78 s for n = 2, 3, 4,
and 457 s with 23 properties decided for n = 100); 43 verdicts are correct for n ≥ 3, and three
are unknown as expected (two counterexamples outside Lemma 7.5, one proof by Kind 2). On
bank, the three properties proved with 2 users are proved for every n ≥ 2 in 15–16 s, for any n
asked for; the normal mode with 100 users does not finish. With one number of users per
task, the verdicts on the regressions are unchanged, and most of their checks use 1 user;
on vault_v2, the counterexample of `Two_steps_drainability` is found with 5 users in 17 s
(75 s with 10 users, the former cutoff of the file).

### 7.6 The combined mode, and every number of users

The parameterized mode decides fewer properties than the exact checks with n users in three
cases (limits above): ghost sums are weaker than exact sums, a proof by Kind 2 with N users
says nothing about n > N users, and a counterexample with N users may not extend to n.
The users mode (`--users_mode`, `verify.users_mode_of`) chooses the numbers of users:
`exact` (n users), `parameterized` (Sect. 7.5) or `combined` (the default).

A *side* is the check of a property with one number of users m (`_Side`, `_rounds`): the
tasks of Sect. 6, in rounds with doubling budgets, with ghost sums and the cutoffs of
Sect. 7.5 on the parameterized side. A side has a *goal*, the users its verdict is about
(n, or none for every n ≥ 1). On the parameterized side, a counterexample that does not
extend to the goal gives an unknown outcome, as in Sect. 7.5. The sides of a check advance
one round each in turn, in a fixed order, so Kind 2 runs one job at a time; each side has
its own budgets, so no time is split by a constant.

**Combined mode, n users** (`_drive_combined`). If the property has a cutoff N ≤ n, the
parameterized side P (N users) and the exact side E (n users), in this order; otherwise E
only. The first valid or invalid outcome is the verdict. P only proves: Houdini and the
check on a free state (tasks 1 and 2); it ends when that check is refuted under its
strongest premises. E searches for counterexamples with n users, and runs Kind 2 on the
transition system: on P, a proof by Kind 2 with N < n users would not decide n, and a
counterexample with N users decides n only if it extends. Kind 2 of E gets all the time
left (the rule of Sect. 6) only once P has ended. On the regressions (3 users, 10 s per
property), P with all the tasks took the first 7 s of owner `P2_true` (the search for its
counterexample to induction, and fuzzing), and E did not reach Kind 2, which proves it in
8 s in exact mode.

**Proposition 7.9.** Every verdict of the combined mode holds for n users.

*Proof.* A verdict of E is one with n users. A proof of P holds for every n' ≥ max(c_H, u)
(Prop. 7.7), and max(c_H, u) ≤ N ≤ n, since the cutoffs of the checks are bounded by those
of `Checks.cutoff`. A counterexample of P is a verdict only if it extends to every n' ≥ m
for its number of users m ≤ N ≤ n (Lemmas 7.5, 7.6). ∎

**Every number of users** (`n_participants` = `any`, `_drive_any`): the claim is that φ holds
in S_n for every n ≥ 1. With a cutoff c of the property, the sides are P (c users, no goal)
and the exact sides E_m for m = 1, ..., c − 1; without one, E_1. When P has not proved φ and
all the exact sides have ended before the deadline, the exact side with one more user
starts (best effort: a counterexample may need more users than the cutoff, e.g. registry
`At_most_two`). Kind 2 gets all the time left only on a side alone.

**Lemma 7.10.** If φ fails in S_m for some m ≥ 1, it does not hold for every n ≥ 1.
*Proof.* Immediate. ∎

So any counterexample is a verdict, also one of P that does not extend.

**Lemma 7.11.** If φ holds in S_n for every n ≥ L, and in S_m for every m < L, it holds for
every n ≥ 1. *Proof.* Immediate. ∎

P gives the first premise with L = max(c_H, u) (Prop. 7.7); L ≤ c, since the counts of
`Checks.cutoff` bound those of the checks (Sect. 7.5). The exact sides E_1, ..., E_{L−1} give
the second. If need(¬φ) = 0, Cor. 7.8 applies to every proof with M users, whatever its
method, since each one is about the reachable states of S_M: a proof on E_M (by Kind 2, or
by invariants) covers every m ≤ M, and so does the proof of P, with M = L. Then the proof of P
alone gives every n ≥ 1. Once P has proved φ for every n ≥ L, the exact sides E_m with
m ≥ L stop: they cannot change the verdict. Otherwise the outcome is unknown, with what is
proved: "true up to k users" (E_1, ..., E_k), "for m users" (proofs after the first gap),
"for every n ≥ L users" (P). If a side ended with an error (of Kind 2), the outcome is that
error, as with n users. A run of Kind 2 stopped at its time or memory limit before reporting
on the property (e.g. at the time limit while parsing the program of many users, where Kind 2
reports its timeout as an error) gives no verdict, not an error. In exact mode with `any`,
only the exact sides run.

The *scope* of an outcome (`Outcome.scope`) says what the run established, not what was
asked:
* n users, a verdict without the cutoff: "only for n users (cutoff c > n)" for a proof (or
  "(no cutoff: ...)"), "counterexample with n users"; without a verdict, the reason alone;
* n users, the cutoff c ≤ n: "for every n ≥ L users" for a proof of P (with "; property
  checked with u users" if u ≠ L); "only for n users" or "counterexample with n users" for
  a verdict of E; "no verdict with n users, nor with the cutoff c" without a verdict;
* parameterized mode: as above, and "counterexample with m users, for every n ≥ m (...)"
  for a counterexample of P that extends (Lemmas 7.5, 7.6);
* every n: "n ≥ L by invariants, n < L one by one", or "n < L by the proof(s) with M
  users, which hold(s) for fewer users" (Cor. 7.8); "counterexample with m users"; without a
  verdict, "true ...; no verdict with m users, ..., nor with the cutoff c".

### 7.7 Reduction by symmetry of the checks on free states (2026-10-24)

The checks on free states expand the address quantifiers into conjunctions over the addresses,
so a property with k universal address variables has about (n + |contracts|)^k cases with n
users: vault `Two_steps_drainability_non_inflation` (a, b, c, two method variables) has
9 (n + 1)^3 cases, 6561 with its cutoff of 8 users (2.1 MB of Lustre and 21 s of encoding with
5 users); lending `Health_non_interference` 456 cases with its cutoff 6. Most cases are the
same up to a renaming of the users.

Claim. Let G = ∀s. P(s) → Φ(s) be a check on a free state s, where P (the invariants, the
built-in facts, the sum and witness premises) names no user, i.e. P(π s) ⟺ P(s) for every
permutation π of the users (π acts on the keys of the maps, on the address values of the fields,
and leaves null, the contracts and the ghost sums unchanged). Let ∀a. ψ(a) be an address
quantifier of Φ in positive position: reached from the top of Φ only through conjunctions, the
conclusions of implications, universal quantifiers, and modalities whose next state is a term
(`inline`, no existential parameter), and let B be the users bound by such quantifiers around
it. Then G is valid iff it is valid with ∀a. ψ(a) replaced by the conjunction over the
contracts, the users of B, and one user not in B.
Argument. (1) The universal quantifiers in positive position can be moved to the front:
A → ∀a.ψ ⟺ ∀a.(A → ψ) and (∀a.ψ) ∧ χ ⟺ ∀a.(ψ ∧ χ) (a not free in A, χ), and
⟨t⟩∀a.ψ ⟺ ∀a.⟨t⟩ψ because the transition is a function that does not depend on a. So
G ⟺ ∀ā. ∀s. P(s) → Ψ(s, ā), with ā these variables. (2) For a permutation π of the users,
∀s. P(s) → Ψ(s, ā) ⟺ ∀s. P(s) → Ψ(s, π ā): substitute π s for s; P is invariant, and
Ψ(π s, π ā) ⟺ Ψ(s, ā) since Ψ names no user other than those of ā (its other address
quantifiers, not reduced, range over all the addresses, a set invariant under π; the
transitions commute with π, Sect. 7.4). (3) So G needs one tuple ā per orbit, i.e. per pattern
of equalities of its components with the users. A conjunction splits the check
(∀s. P → (ψ1 ∧ ψ2) is the conjunction of the checks of ψ1 and ψ2), so only the variables on one
path matter together; choosing each of them among the contracts, the users of the variables
before it on the path, and the next user gives one representative of each orbit.
The reduction stops at a disjunction: in (∀a.A) ∨ (∀b.B), the variables a and b must be chosen
together, and choosing b like a misses b = u2 when a = u1 (`tests/test_symmetry.py`, Either).
It also stops at negations, premises, existentials, the terms of a modality (sender, value and
arguments: a quantified boolean argument is a term, and its reduced value would be weaker; an
audit found a false property proved that way, `tests/test_symmetry.py`), and constructs other
than the above; it is
used for the property of a check on free states and for the conclusion of a step of Houdini,
never for a check at a concrete state (not invariant under π) or for Kind 2 on the transition
system (where it would weaken the induction hypothesis). `KINDHML_SYMMETRY=0` turns it off.

The number of users of the check, and so the cutoffs (Sect. 7.2-7.5), do not change: the free
state still has n users; only the cases of the conclusion are fewer. With the reduction, the vault
check has 135 cases for every n >= 3 (1.3 s of encoding with 8 users).

### 7.8 Candidate witnesses of an existential over a method (2026-10-24)

A property with `∃f : method. ∃args : calldataargs. ψ` in positive position may have no cutoff
where an instance of it has one: lending-simple-real `Liquidation_defence_exists`, whose negation
has the liquidator existential under the universal over the arguments, has none; its instance
with f = repay and args = (debt[a]) is `Liquidation_defence`, which has cutoff 4. An instance
implies the property (introduction of the existentials), so a proof of an instance for every n
proves the property for every n. `witness.instances` gives the instances of the first such
existential: each procedure p, and terms of the types of its parameters built from the state
and the address variables in scope (the entries of the maps of that type at those variables,
the scalar fields of that type; for an address, those variables, the contracts and null; for a
boolean, true and false), the procedures with fewer combinations first, at most 64. A term fits a
parameter if their types are equal, or if the parameter is int and the term uint (uint fields
are nonnegative in reachable states): an int term for a uint parameter can be negative, the call
then reverts by its uint guard, while the arguments of the property range over the naturals,
so the instance would not imply the property (a false property was proved that way,
`tests/contracts/witness/uint.sol`; fixed on 2026-10-25). The terms
replace the arguments only if every modality with f is at the state of the existential (not
under another modality, where the terms would denote values of a later state), and no
quantifier in ψ binds a variable of the terms; otherwise there is no instance.

Guard terms (2026-10-25) come before these terms: for a numeric parameter x of p, the terms t
of the conjuncts `t >= x`, `x <= t` and `x == t` of the requires that start the body of p, with
msg.sender replaced by the sender of the modality (a contract or an address variable in scope;
otherwise terms with msg.sender are skipped), if t is built from fields, entries of maps at
those variables or at contracts, +, - and *, and fits x (a difference is int). Such a guard
often names the amount a strategy needs: the defence of lending-real is repay(sdebt[a] * idx),
the whole debt, a product that the terms above do not contain. With them the 4 lending_real
`Liquidation_defence` rows are proved for every n in about 20 s each (server, 2026-10-25). The
argument for soundness is unchanged: any term of the right type gives an instance.

With every number of users (combined mode) and no cutoff, a side of `_drive_any`
(`verify._witness_rounds`) checks the instances that have a cutoff and need no idle user
(Cor. 7.8) on a free state with the invariants of Houdini (cutoff c_H), one instance per Kind 2
run, from its smallest premise set to the strongest (a refuted instance goes on with the next
set), the budget of a check doubled after each pass over the instances, in rounds alternating
with the exact sides. In one Kind 2 run, the 64 instances of `Liquidation_defence_exists` were
all undecided after 300 s; one at a time, each is decided in 0.5 s (63 refuted, `repay(debt[a])`
proved; `experiments/witness/`). A proved instance proves the property for every
n >= L = max(c_H, u), u the cutoff of its check, and, since it needs no idle user, for every n < L (the proof with L users
holds for fewer users); the scope names the instance. A refuted instance refutes nothing.

Disjunctive instances (2026-11-06, `witness.Cases`). A disjunction of instances implies the
property too, as each of them does (the existential is in positive position), so its proof
proves the property, by the same argument. A defence may need a case split: on lending_int_v2
`Liquidation_defence` (true), the borrower sets the price to 1 if it has no collateral (every
liquidation then needs collateral) and to a price above its debt otherwise (it becomes
healthy); no single call does both, and the row was open after 3 h. Written by hand as a
property, `setPrice(1) || setPrice(sdebt[a] * idx)` was proved for every n in 2 s. The cases
are found by counterexamples (CEGIS):
* a pool of calls, as the instances but with more terms: the constants 0 and 1 and the
  products of two terms, ordered by the kind of the terms (fields, then constants, then
  products), each over all the procedures (`choices` with `extended`, at most MAX_POOL =
  2048 calls). Ordered procedure by procedure, setPrice, the last procedure with one
  parameter of lending_int, fell out of the first 512 calls;
* at the first refutation of an instance, its counterexample with the strongest premise set
  (one more Kind 2 run) is recorded, and every call of the pool is evaluated there (the
  bounded evaluation of the fuzzer; 1.3-1.7 s for 1473 calls on lending_int_v2). The
  fewest calls that together hold at every recorded state where some call holds (greedily,
  at most MAX_CASES = 3, the earlier call of the pool on a tie) are the cases of the next
  instance, if not tried before; it is checked next, with the strongest premise set only.
  The last counterexample goes first: the counterexample of the last disjunctive instance is
  where its cases fail.
The choice is a heuristic: a recorded state need not be reachable, and only the check of an
instance proves anything; the bound variables of each case are renamed apart. The
counterexamples are taken once the instances with guard terms are checked: the 12 rows
proved by an instance in the run of 2026-11-06 were all proved by one with a guard term, and
with counterexamples from the start lending_real `Liquidation_defence` took 61 s instead of
16 s (the 16 rows proved by instances: 380 s before, 335 s after). The crafted contract
`tests/contracts/witness/cases.sol` is proved through `price(1) | price(d[a] * r)` after 6-8
counterexamples. On lending_int_v2 `Liquidation_defence`, the witness side alone proved it in
526 s, through `deposit0(w0[a]) | setPrice(1) | setPrice(w0[a] * idx)` (the 9th disjunctive
instance, after 70 counterexamples; the price w0[a] * idx is above the debt, since
w0[a] >= sdebt[a] * idx / 1000).

Targets of the witness side (2026-11-06). A counterexample state of an instance where no call
of the pool holds is a free state (it satisfies the invariants) where the property itself may
fail: it goes, as a counterexample to induction, to the fuzzers of the exact sides, which have
none of their own for a property with an existential over a method (through `context` in one
process; through the coordinator in parallel, `parallel.Coordinator._relay`). A counterexample
found from it is confirmed by the exact check, as any other, and has its own number of users
(`Outcome.users`, in the scope). On lending_int `Liquidation_defence` (false; never refuted
by the tool), these states have the shape of the counterexample of its ground truth (a debt
that `repay` cannot clear because of rounding, an unhealthy borrower whose tokens cover the
debt but not a defence), with values that are not reachable (idx = 2001, an oracle null).

Numeric witnesses (2026-11-06, `numwit.py`). The same introduction of existentials applies to a
block of existentials over numbers after the universal prefix of a property: `forall x .
exists y . psi` holds if `forall x . psi[y := t]` does, for terms t over x and the numeric
fields at the state of the block (a y under d modalities becomes old^d(t)). The instance is
universal: it may have a cutoff where the property has none. The terms come from samples
(reachable states of the fuzzer, the most informative of 40: fields outside -1, 0, 1; random
values of x outside -1, 0, 1): a y with an equality y == e under calls takes the value of e
after them (the interpreter), the others (at most 2) get candidate terms (sums, differences
and products of up to three of x, the fields, 0, 1), kept if psi holds at every sample; each
storage y then takes the simplest term with its values. With samples where v == 0, division
first gave c3 := c1, which every sample satisfied. additivity and division `P1_true`
(`forall c1 c2 . exists c3 v12 v3 . forall a . ...`: no cutoff, open in every run) are proved
for every n in under 5 s, with c3 := c1 + c2 (c1 * c2) and the values of v after the calls.
Two soundness fixes (2026-11-08): a y of type uint ranges over the naturals (the encoding
guards it with y >= 0), so its instance has the conjunct t >= 0; without it, the false
`tests/contracts/witness/numwit.sol` Uint_false (`forall c . exists d : uint . ... add(d) ...
v == old(v) + c`) was proved valid through d := c. An occurrence of y inside old(...) is one
state earlier: it becomes old^(d-1)(t) (before, old(old(t)) went above the state of the
property, an encoding error). Only integer blocks and prefixes are instantiated. The two rows
of the benchmark proved by numeric witnesses have int existentials, and are unchanged.

Partial numeric witnesses (2026-12-14, `numwit.partial_instances`; switch
KINDHML_PARTIAL_WITNESS). A block `forall ū . [P ->] exists ȳ . psi` of existentials over
numbers (int or real) may be undecided by the solver with all of ȳ free, and decided with one
of them fixed. A partial instance fixes one y to a term t and keeps the others: `forall ū .
[P ->] exists ȳ\y . psi[y := t]`, which implies the property (introduction of the
existential); for a uint y, it has the conjunct t >= 0. y is the first existential passed to
the first modality of psi (the amount of the first call determines the states after it), else
the first of the block. The terms, at most 8, in order: the guard terms of that parameter
(Sect. 7.8) that fit the type of y, the scalar fields of the called contract, the map entries
at the address universals, the other scalar fields. The proof task checks them after its
attempts on the property in each round, at most 6 budgets of the round in all (z3 directly,
else Kind 2): the pairs (instance, premise set) in turn, the sets of `Checks.premises` and then
all the assumed invariants (switch KINDHML_PARTIAL_ALL_PREMISES), each check with its own
budget, from the first one (4 s) and doubled after each cycle over the pairs (the budget of
the rounds has grown while Houdini ran). A proof of an instance proves the property; a refuted
pair drops the pairs of its instance with that set and the smaller ones; on an exact side, a
set that refuted the property drops the pairs with its subsets (the same free state refutes
every instance). Designed on lending-amm (real) Liquidation_attack_exists, where no check of
the property was decided and the instance x := AMM.r1 (the amount of the first swap) was
proved in 0.9 s with all the assumed invariants, in 93 s and not at all with the two sets of
`Checks.premises` (2026-12-13). In the tool, the instance is proved on the exact sides with
2-4 users (1-7 s), not on the parameterized side (unknown in 120 s with each set), so that row
stays open. A short first cycle before the first attempts after Houdini (switch
KINDHML_PARTIAL_FIRST, off) decided no row and delayed false rows by up to 72 s. In the chain
rounds (Sect. 7.9), an undecided chain instance adds its partial instances, checked from the
next round on.

### 7.9 Instances of a chain of existentials over methods (2026-10-25)

`forall xs . premise -> exists f1 args1 ... fk argsk . << s : C.f1(args1) >> ... << s :
C.fk(argsk) >> body`, k >= 2 (lending `Liquidation_attack_any`, k = 3: some three calls of the
attacker increase its net worth). Sect. 7.8 instantiates only the first existential, and only
without a cutoff; this property has one (4 or 5) and no proof with it: its 4 true rows were
open in run E. An instance fixes the methods g1, ..., gk and the address arguments (terms in
scope: the variables xs, the contract, null), and keeps the numeric arguments as existential
variables quantified before the chain: their values are chosen at its start, like those of
args_i, so the instance implies the property (introduction of the existentials). A proof of
an instance that has a cutoff and needs no idle user proves the property for every n, as in
Sect. 7.8.

There are |procedures|^k sequences (1331 on lending-real, 4913 instances on the crafted pool
with the choices of the address arguments), and a check takes about 1 s, so the order decides.
`chains.Search` scores the sequences at sample states, and the instances are tried from the
best (`verify._chain_rounds`, a side of `_drive_any`, now also with a cutoff):
* sample states: models of C(s) and the premise on a free state (z3; the check of the property
  weakened to `premise -> false`, whose proof would prove the property), then the
  counterexamples of the instances tried (counterexample-guided, as CEGIS). They need not be
  reachable: the proof of an instance is on such free states. Reachable premise states are
  rare (1 random state in 64,776 on lending-simple-int), and BMC finds one no faster than the
  fuzzer (depth 5 in 31-36 s on lending-simple; none in 120 s on lending-real);
* at each state and assignment of xs where the premise holds (at most ENVS = 1), a sequence gets
  the best margin of body (L - R for L > R) over K = 4 runs of its calls with sampled arguments (the numbers of the
  state, their halves and doubles, boundary values); margins, not truth values, because random
  arguments rarely make body true, and then most sequences would tie (robustness of a formula,
  as in the falsification of cyber-physical systems);
* rank: first by the number of states with a positive margin, then by the sum of the ranks at
  each state (margins of different states are not comparable); a new state is scored once.
Only the contract and the property are used, never other properties of the specification
(2026-10-25, with the user). Prototype (`runs/scratch-20261025/chain/chain.py`; server, 300 s
after the invariants): the 4 true rows proved at the first or second instance, 11-34 s after
the invariants (scoring 1000 sequences at a state takes about 9 s); in the order of the source,
the crafted pool was proved at instance 1138 (229 s), lending_simple_real_v2 not at all (402 of
6859 tried); the false rows and `pool_oracle.sol` were not proved (they cannot be: every proof
is checked by the solver). The prototype scored with K = 8 and ENVS = 2 (9-16 s per state); with
4 and 1, 2-4 s per state, and lending_real_v2 and lending_simple_real_v2 were proved after 2 and
3 instances, 14 s and 11 s after the invariants. In the tool, the first round of the side gets
CHAIN_FIRST_ROUND = 30 s (with 4 s, then 8 s, the instances came 3 rounds later, 330-420 s after
the invariants, as the rounds of the other sides take 60-100 s there). These values are
provisional (measured on these rows only).

Chains on several contracts (2026-12-14; switch KINDHML_CHAINS_MULTI). The modalities of a
chain may call different contracts (lending-amm Liquidation_attack_any: a swap on the AMM, a
liquidation on Lending, a swap back): the procedures of the i-th call come from its contract,
and the sequences are the product of these lists. Reverted samples (2026-12-14; switch
KINDHML_CHAINS_REVERTS): in a sample in which a call reverts, that call leaves the state
unchanged (with the flag set), so the sample does not run the strategy that the search looks
for, but its margin is that of the other calls. It now ranks below every sample without a
reverted call, and counts no win (a ranking only: the instances are still proved by the
solvers); an instance is a sequence
with the address arguments of its best sample, and a sequence is tried again when a new state
gives it other address arguments. On the crafted `tests/contracts/chain/pool_two.sol`, every
instance of liquidate had the attacker as the borrower, from reverted samples, and the search
ended without a proof in 300 s; with the change, the property is proved
(`tests/test_chains.py`).

### 7.10 Exact checks by enumeration of the arguments of calls (2026-12-14)

`enumeration.py`, switch KINDHML_ENUM_EXACT; designed on the lending-amm rows (int
Liquidation_attack_any), with no property used as a hint. A candidate counterexample of the
fuzzer or of the completion is confirmed by the exact check of the property at its state
(`exact` in `verify._rounds`). With an existential over the integer arguments of calls, z3
and Kind 2 may leave this check undecided: at the 3-user state where int
Liquidation_attack_any is false, Kind 2 with cvc5 did not decide it in 900 s. The enumeration
decides such checks with the reference interpreter. It runs first with a small limit (2,000
runs in all, `QUICK_CASES`: most states are decided at once), then, if undecided, after z3
directly and before Kind 2 with the full limit and at most half of the time left (where Kind 2
decides, an undecided enumeration took 33 s of each check on lending_int
Liquidation_attack_any); only for integer programs, and only at states of the interpreter.

The argument, in four lemmas (LENDING-AMM.md, Sect. 8.5):

* Lemma 0. If y does not occur in the call of a modality M (sender, procedure, arguments,
  value, blocks), `exists y . M phi` is equivalent to `M exists y . phi`, and likewise for
  forall: the transaction does not depend on y. `normalize` moves every quantifier as deep as
  this, the exchange of quantifiers of the same kind, and the rules for a connective whose
  other side does not mention the variable allow (the last ones for nonempty domains, so not
  for methods). A property is enumerable if then every quantifier over integers or
  calldataargs stands, with others of the same kind, just above a modality whose arguments
  it is: as one whole argument, or the whole record, and nowhere else.
* Lemma 1. A run of the procedure with its numeric arguments as symbols (`_SymRun`): values
  are integers, affine forms, or opaque (a product of symbols, a division or a modulo
  involving them; a zero divisor reverts the concrete call). It records the conjuncts of the
  requires that are linear in the symbols, and the implicit requires (uint values
  nonnegative); a branch, an index, an address or an amount of ether that depends on a symbol
  makes the enumeration not applicable. The concrete run takes the same branches, so every
  call that does not revert satisfies the recorded constraints; those with one symbol bound it.
* Lemma 2. An argument without both bounds is a guard parameter if, in the run (`_GuardRun`),
  it occurs only as a whole side of comparisons that are conjuncts of requires, with a concrete
  other side; any other use, or a guard value left in the state, makes the enumeration not
  applicable. The values that satisfy the recorded comparisons give calls that do not revert
  and reach the same state; the others revert. One value stands for all.
* Lemma 3. A reverting call leaves the state with the flag set, whatever its arguments
  (`Interpreter.step`): the modality is then evaluated there, not false. So `exists v . << m(v)
  >> psi` holds iff some vector of the finite set (bounded arguments over their intervals,
  guards at one value, addresses and booleans over their domains) gives a call that does not
  revert and a state where psi holds, or psi holds at the flagged state and some call reverts
  (an argument above its bound, a guard that violates a comparison, or an observed revert).

The evaluation is three-valued (`Enumerator`): None where the enumeration does not apply or
exceeds its limit of runs of the interpreter (KINDHML_ENUM_CASES, 100,000 for each outermost
enumerated call). The connectives and the finite quantifiers combine the values as in Kleene's
logic, so a pair (a, b) whose existential exceeds the limit does not hide another pair at
which the property is false. A division by zero in the formula (unspecified in the encoding)
also gives None. The verdict trusts the reference interpreter for the calls of the formula;
the fuzzer already computes its states with it.

At the states of E10: int Liquidation_attack_any true at s1 (98 runs) and false at s2 (1,680
runs, 0.03 s); a brute force over all amounts in -1..4 at s2 (452,965 sequences) agrees.
Tests: `tests/test_enumeration.py` (agreement with the bounded evaluation over a domain that
covers the bounds, calldataargs, the domain of an int variable for a uint parameter, the
moves of quantifiers, no answer where a lemma does not apply, the limit).

### 7.11 Search towards the premise of a property (2026-12-15)

`extend.premise`, `extend._PremiseDistance`, `Completion` with a goal, `Completion._region`,
and the fuzz task of `verify._rounds`; switches KINDHML_PREMISE_COMPLETION (all of it) and
KINDHML_PREMISE_DISTANCE (the walks towards the premise). Designed on lending-amm int
Liquidation_attack_any (with no property used as a hint). Random traces rarely reach the states
where the premise of an attack holds (3 of about 100,000 states there).

* The premise of `forall u . A1 -> forall v . A2 -> ... -> C`, with the Ai about one state, is
  `exists u . exists v . A1 && A2 && ...`, without the quantifiers whose variable the Ai do not
  use. Lemma: every state where the property is false satisfies its premise (the negation is
  `exists u . A1 && exists v . A2 && ... && !C`, and dropping a quantifier only weakens). The
  premise has no modality and no quantifier over the arguments of calls.
* The distance of a state to the premise: the least, over the values of its existential
  variables (addresses in our families), of the sum over the conjuncts of 0 if it holds, else
  1 plus, for a comparison of numbers, its gap relative to the larger value, at most 1 (the
  branch distance of search-based testing). It is 0 exactly at the states of the premise.
* For a property with a premise that the enumeration covers (Sect. 7.10), three searches feed
  the exact checks: (1) walks of the fuzzer towards the premise, keeping the closest state of
  each (as the walks towards a counterexample to induction); (2) a completion whose goal is the
  premise: z3 looks for one transaction from such a state (or a state by key) after which the
  premise holds; (3) random walks of 4 transactions from the states of the premise found (the
  seeds, at most 1,000), proposing each new state (by key) that is still in it. (1) and (3)
  run in the fuzz task, in turn; (1), (2) and (3) in the extend task, which also keeps the
  completion towards the negation (the two completions share its budget).
* In the fuzz task, the walks propose states during at most half of the window (the random
  search during the rest). As for the other searches of the task, the check of a state has
  the time left in the whole window, and an undecided state enters the list of pending
  candidates, which the next windows check first.
* These states are many and nearly all satisfy the property, so each is checked by the
  enumeration first (`premise_state` in `verify._rounds`). A false one is a counterexample
  (Lemma 3 of Sect. 7.10), with its trace; its solver is marked "+premise". An undecided one
  goes through the filter of the random candidates (`Fuzzer.violates`, the bounded
  evaluation); if the filter finds the property false there, it gets the exact check without
  the enumeration (Kind 2), as a random candidate does; otherwise it is dropped. Without this
  step, lending_int Liquidation_attack_any and Liquidation_defence, whose counterexamples the
  enumeration does not decide and Kind 2 refutes, were lost (refuted in 210 s and 175 s with
  it, 226 s and 393 s with the whole search off).

The queries of the completions substitute the values of a state through the C API of z3, with
the sorts checked once per state (`extend._Substitution`; z3.substitute checks them at each
call): equal results, 9 times faster.

On lending-amm int Liquidation_attack_any (harness of LENDING-AMM.md Sect. 8.8, 600 s, the
completion alone, 2 users): the first state of the premise after 43 s with the walks towards
it, 206 s without; the first false state after 192 s and 263 s. In the tool with 2 users only
(the extend task on a core of its own), the row is refuted in 794 s; in the full configuration
(1200 s, 4 cores), in 235-256 s (two runs), where it was undecided before (Liquidation_attack_
exists: 53-55 s). Tests: `tests/test_premise_completion.py`.

Regression (2026-12-15; 125 integer rows with an existential over methods, 600 s, 2 cores;
the enumeration and this search both on, against both off): no wrong verdict, no verdict
changed; 121 rows decided against 122; on the 121 rows decided by both, 5,090 s against
3,447 s (geometric mean of the ratios 0.81). These rows vary much from run to run with the
same code (lending_simple_int_v2 Liquidation_attack_any: 75 s, then undecided twice).

The lost row is lending_int_v2 Liquidation_attack_any, refuted in 349-360 s in four runs with
the search off, by a random candidate (8 transactions) and Kind 2. The row was undecided in
the twelve runs of versions where undecided walk states enter the list of pending
candidates. Our explanation (probable, not verified: the outcome does not say whether a
counterexample came from the list): the counterexample is refuted when the list is checked
again; the first candidate of the list takes the time of that check (half of the fuzz
window), on the 2-user side a round has room for about one such check, and walk states come
first. Three changes were tried and dropped:
1. The checks of the walk states within the share of the walks (half of the window); without
   it, an undecided walk state takes the rest of the window, and in the task log of this row
   the random search had no time in any window. Same 121 rows decided, v2 still undecided,
   and three rows took 1.7 times as long in total (three runs of each; without the change,
   they were refuted mostly through walk states).
2. Walk states kept out of the list: v2 refuted (335 s, 354 s), but lending_int, v3 and v4
   Liquidation_attack_any lost, whose counterexamples found are walk states (12 transactions)
   through the list; 119 rows decided.
3. At most two states of each kind in the list (instead of two in all): v2 still undecided.
A rule that ran the walks only after a window in which no state of the random search was in
the premise never acted: with the checks as above, the random search had no time.
With 8 cores and 3600 s (one run), the row is refuted in 457 s, by a walk state of 58
transactions with 2 users, checked in the walk search itself (not through the list); the
time would also fit a 600 s limit, so the cores made the difference.

### 7.12 Magnitudes of random reals, and the premise before the exact checks (2026-12-17)

`fuzz.MAGNITUDE`, `extend.premise_test`, `outside_premise` in `verify._rounds`; switches
KINDHML_FUZZ_MAGNITUDE=0 and KINDHML_PREMISE_FILTER=0. Found on lending_amm_real_v2
Liquidation_attack_exists (a fee on the AMM), undecided at 3600 s (LENDING-AMM.md Sect. 9.5).

* Its counterexamples need two amounts of different orders: the collateral of the borrower at
  most about 0.2-0.8% of the T1 of the attacker (then the fees of the sale and of the purchase
  back exceed what the liquidation can gain). The random real numbers were in [0, 40], with
  denominators 1, 2, 4 (or taken from the state): among the 7 states of the premise in 600 s
  of traces (2 users), the smallest ratio was 0.33. Now a real number not taken from the state
  is multiplied, with probability 0.4, by 10^k, k in {-3, -2, -1, 1, 2, 3}: 10 states of the
  premise in 600 s, 8 of them counterexamples. Integers are unchanged.
* The magnitudes apply to every other trace only (`Fuzzer._start`): when the fuzzer draws real
  numbers, the trace 2k of a stream is the trace k of the fuzzer without magnitudes (the same
  seed and draws), and the trace 2k + 1 has magnitudes. So a state that the fuzzer without
  magnitudes reaches in k traces is reached in 2k: the magnitudes at most double the traces
  needed, whatever the property. With magnitudes in every trace (first version), a trace
  with j random real numbers had none scaled with probability 0.6^j, and the scaled ones
  mostly reverted: on lending_amm_real (4 users, 200 traces) no borrow succeeded, against 9
  without magnitudes; the filter of the generated invariants (`invgen.generate`, 2 s) kept 96
  candidates instead of 75, the extra ones false (e.g. sum(Lending.debt) <= AMM.r0), and
  Liquidation_attack_exists, valid in 1,797 s on 2026-12-15, stayed unknown in 3,600 s. The
  filter now runs twice as long when the traces alternate, so that it sees about as many
  traces without magnitudes as before. This adds about 2 s to the real tasks that end early
  (amm_real Arbitrage_exists: 8.5 s, and 6.5 s with KINDHML_FUZZ_MAGNITUDE=0; 2026-12-18).
* For a property with an existential over numbers, every new state of the random search is a
  candidate (the bounded evaluation misses the witnesses), and its exact check took about 0.6
  s even where the premise is false: all 3,183 exact checks of a run of that row (1200 s, 4
  cores) were at such states. The fuzz task now first evaluates the premise of the property
  (Sect. 7.11) by the interpreter, and skips a state where it is false: such a state is no
  counterexample (Lemma of Sect. 7.11). Only when the evaluation is exact (quantifiers over
  addresses, booleans, methods) and for properties that the enumeration does not cover (its
  quick runs decide these states already).
* On that row, with both changes and magnitudes in every trace, the tool found a
  counterexample in 438 s (2 users, 10 transactions, 3 exact checks); with the magnitudes
  only, it stayed undecided (3,217 exact checks, all outside the premise). With the
  alternation, it stayed undecided at 3,600 s: the counterexamples are rare in random traces
  (with 600 s of traces of the fuzzer alone: 0-2 counterexample states, with or without the
  alternation), and the 438 s were an early hit of the fixed sequence of seeds. Sect. 7.13
  decides it. Tests: `tests/test_fuzz_magnitudes.py`, `tests/test_premise_filter.py`.

### 7.13 Robustness, and a local search on traces (2026-12-18)

`robust.py`, `fuzz.Trace`, `Completion.local_states`, `premise_state` and `walks` in
`verify._rounds`; switch KINDHML_LOCAL_SEARCH=0. Found on lending_amm_real_v2
Liquidation_attack_exists (Sect. 7.12), undecided at 3,600 s.

* The search towards the premise (Sect. 7.11) now runs on real programs too. On that row it
  reached 837 states of the premise in 3,600 s, against 7 without it, but none was a
  counterexample: the smallest ratio of the collateral of the borrower to the reserve r1 was
  0.20, and the counterexamples need at most about 0.004-0.04. Its states came from few seeds
  (50 values of r1), its walks only appended calls, and each state cost an exact check of up
  to 1.5 s (z3).
* Robustness (`Robustness.rho`) is a quantitative semantics of the bounded evaluation, as in
  the falsification of temporal logics (Fainekos and Pappas, 2009): its sign is the truth value
  of the formula, its size the margin of the comparisons, combined by min and max through the
  connectives and quantifiers, through modalities by running the calls. A quantifier over
  numbers ranges over K = 12 values made from the numbers of the state, times 10^-3 .. 10.
  With the domains of the bounded evaluation, its sign is the truth of `FormulaEvaluator`
  (tested on every property of lending_amm_real_v2, 2 users: no difference).
* The robustness filters the states of the search towards the premise on real programs
  (`premise_state`): the exact check only where it is negative. On that row (fuzzer alone),
  every counterexample state had it negative, and 1-3% of the other states of the premise; it
  costs about 90 ms there.
* The local search (`LocalSearch`) is a hill climbing with restarts on traces: the objective is
  the pair (distance to the premise, robustness of the property), lexicographically; the moves
  change any call of the trace (insert, remove, change an argument, scale the amounts of one
  sender by 10^k) or append one, then replay the trace from its initial state (`fuzz.Trace`)
  and leave out the reverted calls. The restarts start at the seeds of the walks, mostly at
  those whose orders of magnitude were taken least. It runs every other call of the walks of
  the fuzz task.
* Measures on that row, with the fuzzer and the walks alone (no exact checks, 60-180 s, 2 and 3
  users): the walks reached about 15,000 states of the premise per minute, with 0-1
  counterexamples; the local search from fresh traces never reached the premise (hill climbing
  with one random move at a time: distance 2-4 after 50 moves); from the seeds, with the moves
  on the whole trace, it reached counterexamples after 11-125 s, and most of its proposals
  were counterexamples (e.g. 219 of 235); appending calls only, none. The decisive moves scale
  the amounts of one user: a large pool next to a small borrower.
* In the tool (8 cores): the row is refuted in 185 s, by a state of the local search (3 users,
  19 transactions); 936 states of the premise were filtered out, 8 checked exactly.
  Tests: `tests/test_robustness.py`.

### 7.14 Exact checks at a concrete state by splitting finite quantifiers (2026-12-18)

With the local search, lending_amm_real_v3 Liquidation_attack_any (false) became undecided
(3630 s; before: 1726 s and 3577 s). Its walks reach counterexamples within a minute, but no
exact check decides one. The property has three modalities whose methods are variables, so
Kind 2 gets one program with every triple of methods (3 users: 19 million characters, built
in 40 s); at a counterexample state it was unknown after 900 s. Its states of the premise got
1.5 s (Sect. 7.13), and the building of the program alone took 12-40 s.

* `split.py` evaluates the property at a state of the interpreter in three values. The
  interpreter computes the subformulas without modalities and without quantifiers over
  numbers, runs the calls whose arguments are known, and enumerates the quantifiers over
  addresses, booleans and methods. Any other subformula is a leaf. The quantifiers over
  finite types of its leading block (all existential, or all universal) are taken out and
  enumerated (∃x∃y.φ ⟺ ∃y∃x.φ, and so for ∀). A method variable that only
  names the method of calls to one contract C ranges over the methods of C and one method of
  another contract: the calls of the others revert, whatever their arguments. Once a method
  is a constant, a record of arguments used only by its calls becomes its parameters (the
  transition reads only these). Each case is decided by a witness of the bounded evaluation
  (only where nothing below its quantifiers is sampled) or by z3 directly (`direct.py`) on its
  encoding at the concrete states (`FormulaEncoder.at`: every next state substituted, since
  fresh state variables would bring quantifiers over the block number).
* `direct.lift_int_ites`: an if-then-else term of integer sort is taken out of the atom around
  it (P(ite(c, a, b)) ⟺ ite(c, P(a), P(b))). After a call that may revert, the field
  lastBlock is old or new; its branches are numerals, so the atoms fold, and no variable of
  integer sort is needed (it is outside the fragment of nlqsat).
* At the counterexample state, the split has 126 cases, all decided by z3 (about 0.2 s each),
  and finds the property false in 41 s. On lending_real_v3 Liquidation_attack_any, whose three
  calls go to one contract with 11 methods, it has about 1300 cases, and Kind 2 decides the
  counterexample state in 41 s (8 s to build the program).
* `split_or_kind2` (real programs, properties with modalities whose methods are variables):
  the split and Kind 2. The split has the part (its decisions + 1/8) / (all decisions + 1)
  of the time (`split_part`): Kind 2 is the default, and the split earns its part by
  deciding states. The method with the larger part goes first, with its part; the other
  has the rest. On lending_amm_real_v3 Liquidation_attack_any the split decides most states
  at once (169 in 38 s), and Kind 2 none; on lending_real Liquidation_attack_any the split
  decided none in 338 s (about 1300 cases), and Kind 2 decides the counterexample in 19 s.
  With parts by the time per decision of each method, two methods that had decided nothing
  shared the time evenly: on lending_real, the split took the whole budget of the second
  check of the counterexample, which Kind 2 decided a round later (317-319 s for the row;
  150 s with `KINDHML_SPLIT=0`, the same version otherwise).
* A Kind 2 program is not built in `split_or_kind2` with less time left than the last one
  took to build; the first one is built under the deadline of the check
  (`lustre_subst.DEADLINE`; before, it took 34 s of a 15 s check), and if it is not done,
  the time spent is a lower bound for the next. The split has all the time when Kind 2
  would not run in its part (in a run on lending_amm_real_v3, half of the budget of each
  undecided state was left unused). An undecided state that waits in `pending` while Kind 2
  is preferred gets its Kind 2 program then (`keep_program`), as every exact check did
  before the split.
* The states of the premise get the time left while the split is preferred, else 1.5 s as
  before: on lending_real, the filter lets nearly every state of the premise through.
* The checks of one state resume: the decided cases are kept (`Splitter.known`, by the
  states, the case and its values; at most 100 000), so a state proposed again, or checked
  again from `pending`, goes on with the cases left. On lending_amm_real_v3, its states of
  the premise came back with budgets of 14, 7 and 3 s, each too short for the 126 cases.
* A method variable becomes a constant in its calls with arguments even when it has other
  uses (`substitute_calls`; a comparison reads the environment): with
  f == Lending.deposit0 || ... in lending_simple_real Net_worth_preserved, the calls kept
  the variable, their records were not expanded, and 54 of 270 cases were undecided.
* Blocks of universal quantifiers are split as the existential ones: the finite quantifiers
  of the leading block of a leaf are enumerated (a conjunction), and a universal record
  becomes universal parameters. Before, each case of lending_simple_real
  Health_non_interference (forall f . forall args) was left to the encoder, which rejects a
  record that is not the argument of a call whose method is a variable, and so were the
  cases of Net_worth_preserved with a parameter of type address (`transfer0(to, n)`).
* A record shared by calls to several procedures becomes the parameters of all of them,
  each call taking those of its procedure (a record holds the parameters of each procedure
  apart). On lending_amm_real No_theft (Tokens.f(args), AMM.g(args), Lending.h(args)),
  1720 of 1738 cases were undecided before. (Added after the full run of 2026-12-18; of its
  tasks, it changes only the three No_theft rows of lending-amm-real, run again with it:
  valid in 44-51 s.)
* A cross-check against Kind 2 at states of random traces (2 users; lending-simple-real,
  lending-real, two-amms-real, lending-amm-real, all versions; runs/scratch-20261217/rob,
  x21_diff.py): at the 38 states decided by both, they agree (36 true, 2 false), and no
  property valid by the ground truth was found false at a state.
  Tests: `tests/test_split.py`.

## 8. Certificates (`certificate.py`, `derivation.py`, `instances.py`, `certcheck.py`; 2026-12-18)

The definitions, the rules of the derivations, the files and the checker are in
`CERTIFICATES.md`; this section says where the tool builds them.

* `--certificate DIR` (`src/kindHML.py`, `tests/run_all.py`) sets `certify` in `verify.verify`
  and replaced `--cex`. Without it nothing is built: the combiners only find no derivation in
  the outcomes. The initial state of a counterexample of the fuzzer is printed in any case
  (`Outcome.initial`, from `fuzz.Trace.st0`, kept through `pending`, `extend` and `robust`).
* Counterexamples. With the option, Kind 2 writes JSON counterexamples, translated by
  `certificate.kind2_trace` (σ_0 from step 0, the transactions from the streams `t.*`); a trace
  of the fuzzer is replayed by the reference interpreter (`fuzz_certificate`). Both record a
  refutation at the final state (`_refutation`, at most `CERTIFY_SECONDS`), which `reach` and
  Kind 2 did not check before.
* Proofs. Each site of `_rounds`, `_witness_rounds`, `_chain_rounds` and of the strategy kind2
  that returns valid stores a node of `derivation.py` (`free`, `inductive`, `kind2`,
  `instance`, over `houdini`); `_CombinedCombiner.ended` adds a node C and
  `_AnyCombiner.ended` a node A, with the derivations of the exact sides that it keeps in
  `derivations` (before, only P's outcome survived). A node holds names and numbers only (the
  users, the names of the premises and of the generated candidates, the instance as a
  formula).
* `certificate.write` builds the obligations once the verdict is known, from the contract and
  the derivation (`derivation.obligation_files`), in a new process with `PYTHONHASHSEED=0`:
  z3 orders the arguments of simplified terms by the history of the process. The obligations
  of Houdini are made again from the final set of invariants, not taken from the runs, which
  may have been made in another process or for another property. The built-in facts (Sect. 6)
  become obligations here only.
* `instances.implies` decides syntactically that an instance implies the property
  (`CERTIFICATES.md`, Sect. 4.1); it accepts every instance of `witness.py`, `numwit.py`,
  `chains.py` and `fuzz.weakened` in `tests/test_instances.py`.
* The checker builds every obligation again and compares it with the saved file, computes
  every claim again (cutoffs by `cutoff.py`), and runs Kind 2 or z3 on the obligations.
* Costs (`CERTIFICATES.md`, Sect. 8): +2-8% of the wall time in paired runs of 22
  configurations; the obligations (median 0.3 s per certificate, after the verdict) and the
  refutation of Kind 2 counterexamples at their final state (about 1 s each, before it). Not
  the default: about 250 KB of files per certificate.
* Tests: `tests/test_certificates.py` (counterexamples), `tests/test_instances.py`,
  `tests/test_proof_certificates.py` (proofs, and altered certificates that must be
  rejected).
