# Constant-depth threshold circuits with adaptive oracle access to nondeterministic exponential time can be simulated without the oracle

- Hypothesis: #84 NEXP is contained in TC0 ([file](../../hypotheses/084-nexp-is-contained-in-tc0.md), [Lean](../../formal/H084.lean))
- Date: 2026-11-25
- Status: REJECTED
- Lean: [084-constant-depth-threshold-circuits-with-adaptive-oracle-acces-try1.lean](084-constant-depth-threshold-circuits-with-adaptive-oracle-acces-try1.lean)

## Result
Let M be any nondeterministic Turing machine all of whose computation paths have length at most 2^(n^k+k). Take any language L decided by non-uniform, constant-depth, polynomial-size threshold circuits that also contain oracle gates. An oracle gate "ask q" receives an ordered word of polynomially many wires (inputs or earlier gates, with repetitions allowed). It outputs whether M, run on that word, has some computation path that halts in state q.

Result: every such L already has ordinary polynomial-size, constant-depth threshold circuits with no oracle gates.

In words, TC0 equipped with a constant number of adaptive rounds, each making polynomially many queries to exponential nondeterministic search, equals TC0. Queries may be answered negatively, combined by thresholds, and fed into further queries. Since the circuits can negate, count, and hardwire advice, this covers co-nondeterministic exponential time (no path halts in an accepting state), conditions such as "some path accepts and some path rejects", and polynomial advice.

## How it follows from the hypothesis
1. For each state q, replace the accepting set of M by {q}. The computation paths do not change, so the clock is preserved, and the language "M can halt in q on x" is in NEXP (`inNEXP_canHalt`).
2. The hypothesis gives each of these finitely many languages a TC0 family. Their depths and exponents are bounded together by sums over the states.
3. Gate valuations of acyclic circuits exist and are unique (`cons_exists`, `cons_unique`). Hence the output bit of a subcircuit is meaningful for negative answers as well as positive ones (`acc_iff`).
4. Replace each oracle gate by a copy of the circuit for its state and query length. Queries may repeat a wire while threshold gates count sets of wires, so each query position first gets its own relay gate (`bigGate`).
5. Each old level becomes B+2 new levels, where B bounds the subcircuit depth, so wires still strictly increase levels and depth stays constant (`big_lt`).
6. Any consistent valuation of the new circuit restricts to a consistent valuation of the oracle circuit (`big_sem`). Existence for the new circuit and uniqueness for the oracle circuit then show that both accept the same inputs (`compileO`).
7. The total size is a sum of polynomials composed with polynomials, and is bounded by n^X+X for a fixed X (`inner_bound`, `final_bound`, `poly_down`).

## Why the hypothesis is needed
An oracle gate can decide a problem in nondeterministic exponential time outright, so removing it requires small threshold circuits for such problems. No unconditional argument is available: `reverse` proves that Result implies Hypothesis, so an outright proof of Result would settle the open problem. The forward direction carries extra content because it handles adaptive, negated, repeated and counted queries, whereas the hypothesis speaks only about a single language at a time.

```lean
/-- On input `x`, some computation path of `M` halts in state `q`. -/
def CanHalt (M : NTM) (x : List Bool) (q : Fin M.states) : Prop :=
  ∃ (t : ℕ) (c : M.Cfg), M.Reach t (M.init x) c ∧
    (∀ c' : M.Cfg, ¬ M.Step c c') ∧ c.1 = q

/-- All computation paths of `M` have at most exponential length. -/
def ExpClock (M : NTM) : Prop :=
  ∃ k : ℕ, ∀ (x : List Bool) (t : ℕ) (c : M.Cfg),
    M.Reach t (M.init x) c → t ≤ 2 ^ (x.length ^ k + k)

/-- Threshold gates together with oracle gates: `ask q l` sends the word read on
the list of wires `l` to the oracle, with question `q`. -/
inductive OGate (Q W : Type) : Type
  | plain (g : Gate W) : OGate Q W
  | ask (q : Q) (l : List W) : OGate Q W

/-- The wire `w` feeds the gate. -/
def OGate.Feeds {Q W : Type} (w : W) : OGate Q W → Prop
  | .plain g => w ∈ g.wires
  | .ask _ l => w ∈ l

/-- When a gate outputs true, with oracle `R`. -/
def OGate.holds {Q W : Type} (R : List Bool → Q → Prop) (u : W → Bool) :
    OGate Q W → Prop
  | .plain g => g.holds u
  | .ask q l => R (l.map u) q

/-- Acyclic threshold circuits with oracle gates. -/
structure OCircuit (Q : Type) (n : ℕ) where
  size : ℕ
  gate : Fin size → OGate Q (Fin n ⊕ Fin size)
  out : Fin size
  level : Fin size → ℕ
  level_lt : ∀ i j : Fin size, (gate i).Feeds (Sum.inr j) → level j < level i

/-- Acceptance of an oracle circuit relative to the oracle `R`. -/
def OCircuit.Accepts {Q : Type} {n : ℕ} (C : OCircuit Q n)
    (R : List Bool → Q → Prop) (x : Fin n → Bool) : Prop :=
  ∃ v : Fin C.size → Bool,
    (∀ i, v i = true ↔ (C.gate i).holds R (Sum.elim x v)) ∧ v C.out = true

/-- `L` has constant-depth, polynomial-size threshold circuits with oracle `R`,
whose queries have polynomial length. -/
def InOracleTC0 {Q : Type} (R : List Bool → Q → Prop) (L : Set (List Bool)) : Prop :=
  ∃ d c : ℕ, ∀ n : ℕ, ∃ C : OCircuit Q n,
    C.size ≤ n ^ c + c ∧ (∀ i, C.level i < d) ∧
    (∀ (i : Fin C.size) (q : Q) (l : List (Fin n ⊕ Fin C.size)),
      C.gate i = OGate.ask q l → l.length ≤ n ^ c + c) ∧
    ∀ x : Fin n → Bool, C.Accepts R x ↔ List.ofFn x ∈ L

/-- Adaptive oracle access to any nondeterministic exponential time machine adds
nothing to constant-depth polynomial-size threshold circuits. -/
def Result : Prop :=
  ∀ M : NTM, ExpClock M → ∀ L : Set (List Bool),
    InOracleTC0 (CanHalt M) L → InTC0 L
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
**Match.**
- Result fixes one exponential-clock NTM `M`. It gives each oracle gate a state `q` as its question and an ordered list of wires, with repeats allowed. Query length, size and depth are bounded as the English says, and the conclusion is ordinary TC0.
- Depth counts oracle gates, so "a constant number of adaptive rounds" is right.
- The coNEXP, mixed "some path accepts and some path rejects", and advice remarks are legitimate instances. NOT gates and non-uniformity are available.
- "TC0 with the oracle equals TC0" also needs the reverse inclusion, which is trivial. "Search" here means the bit for a halting state, not finding a witness.
- The setup is not vacuous. Finitely many states and symbols give finite branching, and Hypothesis is a fair formalisation of the open statement NEXP ⊆ non-uniform TC0.

**From wild.**
- Result is not provable from known mathematics, since `reverse` shows Result ⇒ Hypothesis. But this also shows that Result is logically equivalent to Hypothesis. It restates the hypothesis in oracle form: (for every NEXP machine `M`, TC0^M ⊆ TC0) ⇔ NEXP ⊆ TC0.
- The hypothesis is used only by instantiating it at the finitely many languages "`M` can halt in `q`". NEXP membership for these is immediate, by changing the accepting set.
- All remaining steps are the generic fact that TC0 is closed under TC0 (constant-depth oracle) reductions. They replace each gate by a constant-depth circuit, add relays for repeated wires, and compose polynomials. This works for any oracle whose languages are in TC0, and nothing about nondeterminism, exponential time or NEXP is used beyond that instantiation.
- The claimed "extra content" (adaptive, negated, repeated and counted queries) is therefore just this unconditional closure property. There is no easy-witness argument, collapse, or other consequence specific to NEXP.

**Novelty.**
- I found no source printing the exact sentence "NEXP ⊆ TC0 implies TC0^NEXP = TC0". I mark it KNOWN as folklore, because it is an immediate corollary of textbook closure under constant-depth reductions. I recall that closure as standard from Chandra–Stockmeyer–Vishkin 1984 and Vollmer's *Introduction to Circuit Complexity*. I did not verify it in those texts.
- I ran three searches and read only their result summaries, not the full papers:
  1. NEXP in non-uniform TC0, with TC0 closure under TC0 Turing reductions. It found that NEXP ⊄ TC0 is still open, plus work on consequences and equivalents, but not this statement.
  2. Constant-depth reducibility with oracle gates and TC0 closure. It found the oracle-gate definition of AC0 reductions, work on classes closed under TC0 reductions, and a qTC0 closure result.
  3. NEXP in P/poly, oracle queries and small-circuit closure. It found the known non-trivial consequence NEXP ⊆ P/poly ⇔ NEXP = EXP = MA (as reported there), but not this statement.
- URLs:
  - [Natural Proofs Versus Derandomization](https://people.csail.mit.edu/rrw/natural-journal.pdf) (search 1)
  - [WeakUniformity](https://people.csail.mit.edu/rrw/WeakUniformity-journal-rev.pdf) (search 1)
  - [AI and the Power of Nonuniform Circuits](https://tagteam.harvard.edu/hub_feeds/3912/feed_items/16586180) (search 1)
  - [Theories for TC0 and Other Small Complexity Classes](https://arxiv.org/pdf/cs/0505013) (search 2)
  - [Agrawal, isomorphism for constant-depth reductions](https://www.cse.iitk.ac.in/users/manindra/isomorphism/ac0-uniform-iso-jcss.pdf) (search 2)
  - [A Generalized Quantifier Concept](https://arxiv.org/pdf/cs/9809115) (search 2)
  - [TC0, Wikipedia](https://en.wikipedia.org/wiki/TC0) (search 2)
  - [On the consistency of stronger lower bounds for NEXP](https://arxiv.org/pdf/2504.03320) (search 3)
  - [Easy witness notes](https://courses.cs.cornell.edu/cs6815/2018fa/easy_witness.pdf) (search 3)

**Verdict:** not worth keeping. It is a correct formalisation of a routine closure lemma, wrapped around an equivalent form of the hypothesis.
