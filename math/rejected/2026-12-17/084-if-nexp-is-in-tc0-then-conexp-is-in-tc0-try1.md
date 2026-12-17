# If NEXP is in TC0, then coNEXP is in TC0

- Hypothesis: #84 NEXP is contained in TC0 ([file](../../hypotheses/084-nexp-is-contained-in-tc0.md), [Lean](../../formal/H084.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [084-if-nexp-is-in-tc0-then-conexp-is-in-tc0-try1.lean](084-if-nexp-is-in-tc0-then-conexp-is-in-tc0-try1.lean)

## Result
Suppose a property of binary strings holds exactly when no computation path of some nondeterministic exponential-time Turing machine accepts (the class coNEXP). Then that property can be decided by a family of polynomial-size, constant-depth threshold circuits. This covers properties like "this succinctly described graph has no Hamiltonian cycle" or "this exponentially long formula is unsatisfiable". They are universal statements over exponentially many objects. The result says each can be checked by a fixed-depth layered network of majority-style gates of polynomial size.

## How it follows from the hypothesis
1. Take L in coNEXP. It is witnessed by an exponential-time NTM M with x ∈ L iff M does not accept x. The same machine shows that the complement of L is in NEXP (`hN` in `main`).
2. The hypothesis gives constants d, c and, for each n, a threshold circuit C of depth below d and size at most n^c + c. C accepts exactly the length-n strings in the complement of L.
3. Every threshold circuit with levels has exactly one consistent gate valuation on each input. The Lean proof shows this through a one-step update map `step`. After k iterations, every gate below level k no longer depends on the starting valuation (`iter_agree`). So iterating past the maximum level gives a fixed point (`exists_fixed`), and any two fixed points are equal (`fixed_unique`). Consistent valuations are exactly these fixed points (`consistent_iff_fixed`).
4. Build `negOut C`. It copies C's gates through an injective relabelling of wires (`Gate.map`, `liftEmb`) and adds one new negation gate on C's output. The new gate's level is one more than every level in C. So the new circuit is still acyclic, has depth at most d + 1 (`negLevel_lt`) and has size at most n^(c+2) + (c+2).
5. Using existence and uniqueness from step 3, `negOut C` accepts x exactly when C does not (`negOut_accepts`). So `negOut C` decides L, and TC0 is closed under complement (`tc0_compl`). Since Lᶜᶜ = L, L is in TC0.
6. The converse also holds (`reverse`). If coNEXP is in TC0, then for L in NEXP the complement of L is in coNEXP, so it is in TC0, and complementing again puts L in TC0. So the Result is equivalent to the hypothesis.

## Why the hypothesis is needed
Whether coNEXP has polynomial-size constant-depth threshold circuits is open. It cannot even be ruled out that NEXP has such circuits. Proving the Result outright would settle that open question, because the Result is equivalent to the hypothesis (step 6). The argument needs the hypothesis to supply circuits for the NEXP language that is the complement of L. After that, the work is the circuit construction and the proof that circuit valuations exist and are unique.

```lean
/-- coNEXP: `x ∈ L` iff no computation path of an exponential-time NTM accepts `x`. -/
def InCoNEXP (L : Set (List Bool)) : Prop :=
  ∃ (M : NTM) (k : ℕ), ∀ x : List Bool,
    (∀ (t : ℕ) (c : M.Cfg), M.Reach t (M.init x) c → t ≤ 2 ^ (x.length ^ k + k)) ∧
    (x ∈ L ↔ ¬ M.Accepts x)

/-- Every coNEXP language has polynomial-size constant-depth threshold circuits. -/
def Result : Prop := ∀ L : Set (List Bool), InCoNEXP L → InTC0 L
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: This should not be kept. The English claim is "NEXP ⊆ TC0 implies coNEXP ⊆ TC0", which is exactly what Result says, so the statements match. But the Result is just the hypothesis applied to the complement language. coNEXP is by definition the set of complements of NEXP languages. Non-uniform TC0 is closed under complement because you can add one NOT gate at the output, which adds 1 to the depth and 1 to the size. That fact is standard textbook material. The writeup itself admits in step 6 that Result is equivalent to the hypothesis, so this is a restatement and not a consequence. All the real work in the Lean proof (`iter_agree`, `exists_fixed`, `fixed_unique`, `negOut`) goes into a modelling detail: showing that the "∃ consistent valuation" semantics of a leveled circuit is well defined so that negation behaves. None of it touches the wild part of the hypothesis. People also routinely write NEXP ⊆ TC0 and coNEXP ⊆ TC0 interchangeably, for example around Williams' lower bound for (NEXP ∩ coNEXP)/1 against ACC0. One web search turned up nothing new. The closure fact is from general knowledge; the search pages didn't state it.

Sources:
- [Wikipedia: TC0](https://www.wikipedia.org/wiki/TC0)
- [Williams, natural proofs journal version](https://people.csail.mit.edu/rrw/natural-journal.pdf)
- [arXiv 2504.03320](https://arxiv.org/html/2504.03320v3)
- [FOCS 2019 paper](https://conferences.computer.org/focs/2019/pdfs/FOCS2019-7pBwCpNH4Mz2L4MJWVl6Xp/5bH6W7fQ2p6orrVK41vwvT/6uRcGCu7QvnBSeR7NgEm9f.pdf)
