# Certificates of KindHML

*2026-12-18. Counterexample certificates (Sect. 3), proof certificates (Sect. 4) and their
checker (Sect. 6) are implemented. Sect. 7 lists the cases without a certificate, Sect. 8 the
costs, Sect. 9 what the tool returned before.*

## 1. Introduction

A *certificate* of a verdict is data from which a separate program, the *checker*, confirms
the verdict without repeating the search that found it. The tool writes one certificate per
decided property when it is called with `--certificate DIR`; without this option it spends no
time on certificates. The option replaces `--cex`.

There are two kinds of certificates.
* A *counterexample certificate* (Sect. 3) justifies the verdict invalid: an initial state
  and a sequence of transactions, which the checker replays with the reference interpreter,
  and the evidence that the property is false in the last state.
* A *proof certificate* (Sect. 4) justifies the verdict valid: a derivation built from a few
  rules, each an instance of a result of the paper or of `DESIGN.md`, whose leaves are
  *obligations*: Lustre programs and SMT-LIB scripts with the answer that Kind 2 or an SMT
  solver must give.

The checker does not trust the search (fuzzing, Houdini's choices, the order of the tasks);
it trusts the components listed in Sect. 2. Sect. 5 gives the files of a certificate, Sect. 6
the checker, Sect. 7 the cases without a certificate, Sect. 8 the costs, Sect. 9 what the tool
returned before.

## 2. Setting, trusted base, obligations

For n ≥ 1, S_n is the system with the addresses null, one address per contract, and the users
u1, ..., un (`DESIGN.md`, Sect. 7). A property φ *holds in* S_n if it is true in every reachable
state of S_n in which all contracts are constructed; it *fails in* S_n otherwise. A verdict
claims one of: φ fails in S_m (for the m asked for, or for some m when every number of users is
asked for); φ holds in S_n; φ holds in S_n for every n ≥ L; φ holds in S_n for every n ≥ 1.

**Trusted base.** A certificate is checked relative to:
* (T1) the encoding: each Lustre program written by the tool expresses the claim stated for
  it (the soundness theorem of the paper for the transition system; `DESIGN.md`, Sect. 7.2,
  for the checks on free states and at concrete states);
* (T2) Kind 2 and the SMT solvers: their answers are correct;
* (T3) the reference interpreter (`reference.py`) implements the semantics of transactions;
* (T4) the results of `DESIGN.md`, Sect. 6-7 (and Appendix B of the paper), cited by number;
* (T5) the functions that compute their syntactic side conditions (`cutoff.py`: the counts
  k(χ), need(¬φ), the idle users). The checker computes them again.

**Definition 2.1.** An *obligation* is a pair (F, a), where either F is a Lustre program with
properties p_1, ..., p_k and a ∈ {valid, invalid}, or F is an SMT-LIB script with one
`check-sat` and a ∈ {unsat, sat}. It is *discharged* if Kind 2 proves every p_i (a = valid), or
refutes some p_i (a = invalid), or if the solver answers a. Each obligation carries the claim
that it establishes, e.g. "Inv holds after any call of Pool.swap0 from a state satisfying C,
with 3 users".

By (T1) and (T2), a discharged obligation establishes its claim. The checker builds each
program again from the contract and the description of the obligation, and compares it with the
saved file; the saved file lets anyone run the solvers without the tool.

## 3. Counterexample certificates

**Definition 3.1.** A counterexample certificate for φ consists of:
1. a number of users m ≥ 1;
2. an initial state σ_0: the balance of every address of S_m (nonnegative), and the block
   number (nonnegative); no contract is constructed and every field has its default value;
3. transactions t_1, ..., t_k, each with its sender, called address, procedure, arguments,
   value and increase of the block number;
4. the final state s_k, as computed by the tool;
5. the values ν of the universal variables of φ that the tool hoisted (when known; for
   information, the checker does not use them);
6. a refutation R of φ at s_k, one of:
   * (R1) evaluation: the reference interpreter evaluates φ, with ν, to false at s_k (when
     no quantifier over numbers is left, and every call of a modality is concrete);
   * (R2) enumeration: φ is false at s_k by the enumeration of `DESIGN.md`, Sect. 7.10
     (Lemmas 0-3 of `enumeration.py`), or by the split of Sect. 7.14;
   * (R3) an obligation (F, invalid), F the check of φ at the concrete state s_k
     (`Checks.concrete_check`), or (F, sat), F the corresponding query of `direct.py`;
7. optionally an extension X: Lemma 7.5, or Lemma 7.6 with a balance b for the added users
   and the idle users of s_k. When the idle users are too few in the trace found, the tool
   sets to 0 the initial balances of the users that take no part in it (`DESIGN.md`, Sect.
   7.4); the certificate then holds the changed σ_0 and its replay, and lists these users.

**Algorithm 3.2 (check).**
1. Replay: s_0 = σ_0, and s_i is the flagged transition of the interpreter from s_{i-1} by
   t_i (a reverted transaction leaves the state unchanged and sets the flag). Compare s_k with
   the recorded final state.
2. Check that every contract is constructed in s_k.
3. Check R: evaluate (R1), enumerate (R2), or discharge the obligation (R3).
4. With X: compute need(¬φ); for Lemma 7.5 it must be 0; for Lemma 7.6, s_k must have at
   least need(¬φ) users idle for b, and b = 0 if `sum(balance)` occurs in the contracts or in φ.

**Lemma 3.3.** If Algorithm 3.2 accepts the certificate, then φ fails in S_m; with X, φ fails
in S_n for every n ≥ m.

*Proof.* σ_0 is an initial state of S_m: the initial states have no contract constructed,
default fields, and any nonnegative balances and block number. By (T3), each step of the replay
is a transition of S_m, so s_k is reachable; all contracts are constructed there. By (T3),
(T4) or (T1)-(T2), according to the form of R, φ is false at s_k. With X, the conclusion for
n ≥ m is Lemma 7.5 or Lemma 7.6. ∎

**Corollary 3.4.** A counterexample certificate with m users, accepted, justifies the verdict
invalid for m users; for n > m users if it has an extension; and for "every number of users"
whatever m is (Lemma 7.10).

The counterexamples of Kind 2 (BMC and the other engines, and `reach`) are translated into the
same form: σ_0 from the state of step 0, the transactions from the streams `t.*`.

## 4. Proof certificates

A proof certificate is a *derivation*: a tree of nodes, each with a rule, the claim it
establishes, and the nodes it uses. A claim is about the property or, below a rule W, about its
instance: holds(φ, n), holds(φ, ≥L) (for every n ≥ L) or holds(φ, all) (for every n ≥ 1). The
claim of a rule H is inv(C, n) or inv(C, ≥c): every formula of the set C is true in every
reachable state of S_n (for the given n, or for every n ≥ c). The checker computes every claim
again, from the claims of the children and the side conditions of the rule; the claims written
by the tool are for the reader.

The *built-in facts* B are what the checks of the tool assume without a proof (`DESIGN.md`,
Sect. 6): the balances are nonnegative (the lemma of the encoding), the fields of a contract not
constructed have their default values (also the sums of its maps, with ghost sums), and
constructed_C → constructed_D when the constructor of C calls D. In a certificate they are
proved: written as formulas B' without guard (∀a, null included, balance[a] ≥ 0;
!constructed_C → the fields of C at their defaults; constructed_C → constructed_D), B' is shown
inductive, and B' is shown to imply the facts that the encoding assumes.

| Rule | From | Obligations | Side conditions | Conclusion | Result used |
|---|---|---|---|---|---|
| H, Houdini | none | for each procedure f, constructors included: C ∪ B ⇒ C after any call of f, with k_f users; initiation of the unguarded candidates; initiation and steps of B'; B' ⇒ B with each number of users used | exact: k_f = n; parameterized: k_f the cutoff of the step, and the checks of B' with each number of users from c to their cutoff | inv(C ∪ B, n), or inv(C ∪ B, ≥ c), c = max_f k_f | induction; Thm 7.3, Lemma 7.4 |
| F, free state | inv(C, x) | φ on a free state with premises C' ⊆ C, with u users (possibly split into cases; with z3 directly, one SMT-LIB script per case) | exact: u = n; parameterized: max(1, k(χ_φ)) ≤ u | holds(φ, n), or holds(φ, ≥ max(c, u)) | Prop. 7.7, Lemma 7.4, the witness premises (Sect. 7.3), symmetry (Sect. 7.7) |
| I, inductive | inv(C, x) | none | φ is a declared invariant, and φ or its unguarded variant is in C | holds(φ, x) | none |
| K, Kind 2 | inv(C, m), if invariants of Houdini are asserted | the program of S_m with the property φ (and the lemmas), valid | the asserted invariants are in C, which holds with m users | holds(φ, m) | soundness theorem |
| W, instance | holds(ψ, x) | none | ψ implies φ by the rules of Sect. 4.1 | holds(φ, x) | logic |
| D, fewer users | holds(φ, N) or holds(φ, ≥L) | none | need(¬φ) = 0, m ≤ N | holds(φ, m) | Cor. 7.8 |
| C, combined | holds(φ, ≥L) | none | L ≤ n | holds(φ, n) | Prop. 7.9 |
| A, every n | holds(φ, ≥L), and for each m < L a premise holds(φ, m), or, if need(¬φ) = 0, any premise with at least m users | none | none | holds(φ, all) | Lemma 7.11, Cor. 7.8 |

**Lemma 4.1.** If every obligation of a derivation is discharged and every side condition
holds, its conclusion is true.

*Proof.* By induction on the derivation; each rule is an instance of the result named in its
row, under (T1)-(T5). For rule H: B' holds in the initial states and is preserved by every
transition, so it holds in every reachable state, and so does B, which it implies; with B, the
initiation of C holds (a guarded candidate is true where a contract of its guard is not
constructed, an unguarded one by its obligation) and the steps give its inductiveness, in S_n,
or in every S_n with n ≥ k_f by Thm 7.3 and Lemma 7.4. In parameterized mode a check of B'
made with its cutoff k holds for every n ≥ k, and one made with n < k users holds for that
n. ∎

**Which derivation for which verdict.**

| Verdict (method, scope) | Derivation |
|---|---|
| inductive | I over H |
| invariants (the check of the property on a free state) | F over H; before Houdini ends (early proof), H has no invariant |
| invariants, "for the instance ..." (partial instance) | W over F over H |
| Kind 2 (`kind2-...`) | K; K over H with `--kind2_invariants assert` |
| `--strategy kind2` | K |
| every number of users by an instance (method, disjunctive, numeric, chain, the premise that never holds) | W over A over F over H |
| combined mode, n users, by the parameterized side | C over its derivation |
| every number of users | A over the derivation of the side with the cutoff and those of the exact sides that cover the m < L |

### 4.1 The instance check (rule W)

`instances.implies(ψ, φ)` decides syntactically that ψ implies φ. Both are first normalized:
old(t) becomes t for a rigid term t (variables, literals, contract addresses, procedures). At a
positive position, a subformula φ' of φ may be replaced by: (1) false; (2) g ∧ ψ', where ψ' may
replace φ'; (3) ψ1 ∨ ψ2, each of which may replace φ'; (4) ∃n. ψ', where ψ' may replace φ' for
a new variable n; (5) for a block φ' = ∃y_1 ... ∃y_k. θ, a formula that may replace
c_1 ∧ ... ∧ c_k ∧ θ[σ], where σ gives each y_i a witness t_i, and c_i is t_i ≥ 0 for a uint y_i
whose witness is not a uint variable:
* a number: a term of +, -, * over variables, literals, fields, map entries, balances and sums,
  of its type; under d modalities it becomes old^d(t_i), the value of t_i at the state of the
  existential;
* a method f with its arguments variable x: a procedure P, not a constructor; each modality
  ⟨s : C.f(x)⟩ becomes ⟨s : C.P(t̄)⟩, with terms t̄ of the types of the parameters of P (a uint
  parameter needs a uint term); f and x occur nowhere else;
* an address: a variable introduced by (4) over the same addresses (null only if y ranges over
  null too);
* no witness names a variable bound inside θ.
At a negative position, true may replace a subformula. Otherwise both formulas have the same
connective, quantifier or modality, with the parts compared in the same way (the polarity
changes under a negation and on the left of an implication), or are equal up to the names of
bound variables.

**Lemma 4.2.** If `implies(ψ, φ)` accepts, then ψ implies φ in every state of every system.

*Proof.* Each rule replaces a subformula by a stronger one at a positive position, or by a
weaker one at a negative position. Rules (1)-(4) are propositional and first-order logic. Rule
(5) is the introduction of the existentials: at the state of the existential, θ[σ] is θ at the
values of the witnesses there (a rigid term and a procedure have the same value at every state;
old^d(t) under d modalities is t at that state). Each value is in the domain of its variable:
a uint by c_i; a method because constructors are excluded (the domain of method variables,
`DESIGN.md`, Sect. 4); the arguments because each term has the type of its parameter (a uint
term is a natural at a reachable state), the other parameters taking their defaults. A domain
is never empty, so a variable not free in θ needs no witness. ∎

The instances of the tool are all of this form: those of `witness.py` (one call, or a
disjunction of calls), of `numwit.py` (a block of numbers, or one of them for a partial
instance), of `chains.py` (methods and arguments of a chain, numbers as new existentials, and
their partial instances), and the weakened property of `fuzz.weakened` (premise → false).

## 5. Files

```
DIR/<contract>/<property>/certificate.json   the certificate (Sect. 3 or 4)
DIR/<contract>/<property>/summary.txt        the same, for a reader
DIR/<contract>/<property>/obligations/       one file per obligation: <i>.lus or <i>.smt2
```

`certificate.json` has the fields:
* `format` (1), `tool` (the commit), `contract` (the path given), `sources` (each file the
  program and its properties come from: the contract, and in a family `spec.hml`,
  `<stem>.hml`, `lemmas.hml`; each with its path and SHA-256), `property`, `formula` (the
  property, printed), `verdict`, `line` (the line printed by the tool), `request` (`users`,
  `users_mode`, `strategy`, `timeout`), `encoding` (`mode`, `expand`, `lemmas`);
* `kind`: `counterexample`, `proof`, or `none` with a `note` that says why there is no
  certificate;
* for a counterexample: `source` (the method that found it), `users`, `ghost_sums`,
  `initial` {`balance`, `block`}, `transactions` (each {`sender`, `contract` (the called
  address), `procedure`, `args`, `value`, `blocks`}), `final` (`balance`, `block`, `revert`,
  `constructed`, `fields`), `refutation` {`method`: `enumeration`, `split`, `kind2` or `z3`;
  `solver`; `universals`}, `extension` {`lemma`, `need`, `balance`, `idle`, `zeroed`},
  `obligations` (each {`file`, `kind`, `expected`, `claim`}), and for a counterexample of
  Kind 2 `kind2_matches` (whether its final state equals that of the replay);
* for a proof: `derivation`, its root node; each node has `rule`, `claim` ({`users`},
  {`from`} or {`all`}), `from` (its children), and the data of its rule: for H `parameterized`,
  `base_users`, `user_invariants`, `generated` (the names of the generated candidates, made
  again by `invgen.named`), `invariants`, `formulas` (the invariants printed); for F `users`,
  `premises`, `split`, `witnesses`, `check` (`kind2` or `z3`), `solver`; for K `users`,
  `engine`, `solver`, `ghost_sums`, `lemmas`, `assumed`, `assume_as`; for W `instance`
  {`text`, `formula`} (the formula as a JSON tree of `syntax.py`); `obligations` (each
  {`file`, `kind`, `expected`, `properties`, `node`, `users`, `claim`}, with `solver`, `engine`,
  `transition_system` when known); `facts`, by node, the data that the checker computes again
  (for H the users of its claim, for F the count of its cutoff).

Values: integers and booleans as such, addresses by name (`null`, the contract names, `u1`,
...), reals as strings ("3/2"). A user who takes no part in the trace keeps its balance in
`initial`; the summary lists only the nonzero balances.

Example of `summary.txt` (the run of 2026-12-18 on `contracts/bank/bank_v3.sol` with 2 users;
the counterexample was found by `reach`). Withdrawals are not allowed in the final state, so
u1 cannot withdraw its funds. The enumeration does not apply to this property (it quantifies
over an unbounded integer n), so the refutation is a check by Kind 2 at the final state. The
universal variable n has three copies in the check (one per expansion of the method
variable); its value is 1 in the copy that matters.

```
Liquidity: invalid after 2 transactions, 2.479s [reach/z3] (counterexample with 2 users)

counterexample with 2 users (found by reach)
initial state: balance[u1] = 1, every other balance 0, block number 0
transactions:
  1. u2 : Bank.constructor()
  2. u1 : Bank.deposit() $ 1
final state: constructed: Bank; balance[Bank] = 1, Bank.funds[u1] = 1, Bank.owner = u2
universal values: q_n_1 = -1, q_n_5 = 1, q_n_9 = -1
refutation: Kind 2 on the property at the final state (cvc5-mbqi); obligation
obligations/1.lus (expected: invalid)
```

Example of a proof (`tests/contracts/witness/lock.sol`, every number of users, run of
2026-12-18). The property has no cutoff; its instance with the call lock(true) has one (2),
needs no idle user, and holds on every free state of 2 users; Houdini proved no invariant, so
rule H has only the obligations of the built-in facts.

```
Defence_exists: valid by invariants, 0.462s [invariants/z3] (n >= 2 by invariants, n < 2 by
the proof with 2 users, which holds for fewer users; for the instance lock(true) of
Defence_exists)

proof: the derivation below, each node with its rule, its claim and its obligations
1 W: the instance lock(true) implies the formula; with every number of users
  1.1 A: every number of users (Lemma 7.11); with every number of users
    1.1.1 F: free state, 2 users, premises (none), kind2 (z3); with every n >= 2 users;
          obligations 1.lus
      1.1.1.1 H: Houdini: 0 invariants and the built-in facts; with every n >= 1 users;
              obligations 2.lus, ..., 11.lus
```

With ghost sums (`--users_mode parameterized`), the extension is shown too, e.g. for
`tests/contracts/parameterized/capped_registry.sol` with 3 users:

```
Someone_registered: invalid after 1 transaction, 1.618s [kind2-BMC/cvc5] (counterexample
with 2 users, for every n >= 2 (2 idle users, 1 needed))

counterexample with 2 users (found by kind2-BMC)
initial state: every balance 0, block number 0
transactions:
  1. u1 : Registry.constructor()
final state: constructed: Registry; every other value at its default
refutation: z3 on the property at the final state (z3/nlqsat); obligation obligations/1.smt2
(expected: sat)
extension: Lemma 7.6, users u1, u2 idle for the balance 0 (1 needed): the property fails
for every larger number of users
```

## 6. The checker

`python -m kindhml.certcheck DIR [--timeout SECONDS] [--solver NAME]` (with `src` on the
Python path) checks every certificate under DIR and prints, per certificate, `accepted` with
the claim it establishes, `rejected` with the first step that fails, or `no certificate` with
the note of the tool; the exit code is 0 if all are accepted. For a counterexample it runs
Algorithm 3.2, after checking that the source files are unchanged (SHA-256) and that the
property is the recorded one:
* R2 is run again: the enumeration (`enumeration.py`) or the split (`split.py`);
* for R3, the obligation is built again from the contract, the encoding and the final state,
  compared with the saved file, and given to Kind 2 (the recorded solver, or `--solver`) or to
  z3; it must be refuted (Kind 2) or satisfiable (z3; in one of its cases if the query is
  split on the constants of an enumerated field);
* the claim must answer the request: m users when m were asked for, fewer only with an
  extension; any m when every number of users was asked for (Lemma 7.10).

The obligations are built in a new Python process (with `PYTHONHASHSEED=0`), by the tool as
by the checker: z3 orders the arguments of a simplified term by the order in which the
process made its terms, so a script built in a process that has made other queries differs
(three of 13 scripts did, 2026-12-18).

For a proof it runs Algorithm 4.3:
1. the obligations and the facts of the derivation are built again from the contract
   (`derivation.obligation_files`, in a new process) and must be the saved ones;
2. the claim of every node is computed again from those of its children (Sect. 4); the side
   conditions are checked: the premises of F and the invariants asserted by K are invariants of
   their rule H; the users of F are at least its cutoff; the printed formulas of H are those of
   the candidates made again; W by `instances.py`; need(¬φ) = 0 for D and for the numbers that A
   covers downward;
3. the claim of the root must answer the request: holds(φ, n), holds(φ, ≥L) with L ≤ n,
   holds(φ, all), or holds(φ, N) with N > n and need(¬φ) = 0, when n users were asked for;
   holds(φ, all) when every number of users was;
4. every obligation is discharged: an SMT-LIB script by z3; a Lustre program by Kind 2 with the
   solver recorded, then the others (each property proved in some run, as the tool does), with
   BMC and k-induction for the checks on free states, with the default engines for a transition
   system. Re-running Kind 2 on a transition system repeats its search: it may take as long as
   the original proof.

**Lemma 4.4.** If Algorithm 4.3 accepts a proof certificate, the verdict valid holds for the
users asked for. *Proof.* Lemmas 4.1 and 4.2, and step 3. ∎

## 7. Cases without a certificate

With `--certificate`, every verdict has a certificate of kind `counterexample` or `proof`,
except in the following cases, each written as kind `none` with its note. None occurred in the
runs of 2026-12-18 (34 counterexamples in a first run; 54 proofs and 15 counterexamples in a
second; 55 proofs and 15 counterexamples in the run of Sect. 8; all accepted by the checker):
* no method refutes the property at the final state of a counterexample within 60 s
  (`CERTIFY_SECONDS`) when the certificate is built: the refutation is then `none`, and the
  checker rejects the certificate. The tool's own exact check had refuted it, so this happens
  only when the refutation must be run again (Kind 2 and `reach` counterexamples, which the tool
  does not check at their final state; z3 and Kind 2 refutations, run once more for the values
  ν) and the solver is slower than before;
* a method finds the property true at the final state (`holds`), or the trace of a fuzzer state
  has no initial state, or its replay does not reach the state of the fuzzer, or the
  obligations of a certificate cannot be built (the note gives the error, `failed` what the
  certificate would have been): errors of the tool;
* a Kind 2 counterexample whose streams are not those of a transition system of the tool;
* every number of users, when a proof for some m < L has no certificate: none of the proofs of
  the tool lacks one, so this does not happen.

An outcome without a verdict (unknown, error) has a certificate of kind `none` with the note
"the outcome is not a verdict"; the checker does not count it as a failure. The obligation of a
proof by Kind 2 on the transition system is checked by a new search, not by the check of a
proof object (that would need Kind 2's `--certif`, later).

## 8. Costs

Without `--certificate` the tool builds nothing for certificates. With it, the cost has three
parts:
* before the verdict, the refutation at the final state of a counterexample of Kind 2 or
  `reach` (the tool does not check these at their final state otherwise): 0.5-1.6 s per
  counterexample on amm-simple-int;
* after the verdict, the obligations, built in a new process: median 0.3 s per certificate,
  2.4 s for the largest (55 obligations);
* the files: 250 KB per certificate on average.

The derivation itself costs nothing: its nodes hold names and numbers. Paired runs of 2026-12-18
(22 configurations of crafted contracts and families, 60 s per property, each run with and
without the option at the same time): 569 s against 525 s of wall time (+8.4%) on the 20
configurations with the same verdicts, and +2.3% on the verdict times of the 69 properties
decided in both. Two Kind 2 proofs close to the limit were decided in one variant only. Run
again 3 times per variant, one was decided in none of the 6 runs, the other in 1 of 3 runs with
the option and 2 of 3 without; the option changes only the output format of Kind 2 (JSON), so
these differences are those of repeated runs. The checker took 404 s on the 74 certificates (61% of the
time of the tool without the option); most of it is Kind 2 run again on the obligations.

## 9. What the tool returned before (2026-12-18)

The inventory that motivated the design. Since then, a counterexample of the fuzzer is always
printed with its initial state, and every verdict has a certificate with `--certificate`.

| Verdict path | Printed | Missing for a certificate |
|---|---|---|
| fuzzer (`fuzz`, `extend`, `+premise`) | the transactions | the initial state (a trace that sends value does not replay); ν; the refutation |
| Kind 2 BMC, `reach` | with `--cex`, the Lustre streams | ν; for `reach`, an exact check at the final state |
| extension to more users | a sentence in the scope | the data of X |
| proofs | method, solver, scope | the premises, the users of each check, the instance, the obligations, the proofs of the other sides of `any` |

Details: `runs/scratch-20261218/certificates/INVENTORY.md` (not in the repository).
