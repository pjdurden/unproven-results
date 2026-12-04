# Exact recurrence of the universe's state and no observable incompatibility between pointer quantities

- Hypothesis: #8 Universe as a cellular automaton ([file](../../hypotheses/008-universe-as-a-cellular-automaton.md), [Lean](../../formal/H008.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [008-exact-recurrence-of-the-universe-s-state-and-no-observable-i-try1.lean](008-exact-recurrence-of-the-universe-s-state-and-no-observable-i-try1.lean)

## Result
Take a finite quantum world that satisfies the cellular-automaton hypothesis. Two things then hold for its actual state ψ(t):

1. **Exact recurrence.** There is a fixed period p ≥ 1 such that, at every time t, ψ(t + p) equals ψ(t) multiplied by a phase. The universe does not just come close to repeating, as finite-dimensional unitary dynamics generally guarantees. It repeats exactly, for all times, with one global period. That period is the order of the automaton's permutation.
2. **No incompatibility between pointer observables.** For every pair of pointer observables A_k and A_l and every time t, applying A_k then A_l to the actual state gives the same vector as applying them in the other order. Their commutator sends the real state to zero at all times. Even when two recorded quantities are, as operators, the textbook incompatible pair σx and σz, the actual state never shows that incompatibility.

## How it follows from the hypothesis
1. **Trajectory lemma (`traj`).** Write ψ(0) = c₀ b(i₀) with |c₀| = 1. By induction on t, ψ(t) = c b(σᵗ i₀) with |c| = 1. In the step, ψ(t+1) = Uψ(t) = c U b(σᵗ i₀) = c d b(σ(σᵗ i₀)), and σ^(t+1) = σ ∘ σᵗ. This uses determinism (clause 1) and the claim that the real state is a single ontological state (clause 3).
2. **Recurrence lemma (`recur`).** The permutation σ lies in a finite group, so its order p is positive and σᵖ = 1. Then ψ(t+p) = c₁ b(σ^(t+p) i₀) = c₁ b(σᵗ i₀). Also ψ(t) = c₂ b(σᵗ i₀) with c₂ ≠ 0. So ψ(t+p) = (c₁/c₂) ψ(t), and |c₁/c₂| = 1.
3. **Commutation lemma (`comm_on`).** At time t, ψ(t) = c b(i). By clause 2, A_k b(i) = μ b(i) and A_l b(i) = ν b(i). The auxiliary computation `key` gives (A_k A_l)ψ(t) = c μ ν b(i) and (A_l A_k)ψ(t) = c ν μ b(i), and these are equal because complex numbers commute.
4. **`main`** combines steps 1 to 3.

## Why the hypothesis is needed
The counterexample in `needs` is a qubit with trivial dynamics, state (1, 0), and two pointer observables σx and σz. Then (σx σz)ψ has second component 1, while (σz σx)ψ has second component −1. Part 2 of the Result fails, so the Result is false in an ordinary quantum world. What forces it is the hypothesis's demand that the real state is always one ontological state, and that this state is a common eigenvector of every pointer observable.

The recurrence part also depends on the hypothesis: a generic unitary such as diag(1, e^{i}) never returns exactly up to a phase. The Lean witness, however, only breaks the commutation part.

```lean
def Result (w : World) : Prop :=
  (∃ p : ℕ, 0 < p ∧ ∀ t, ∃ c : ℂ, ‖c‖ = 1 ∧ w.ψ (t + p) = c • w.ψ t) ∧
  (∀ t k l, (w.A k * w.A l).mulVec (w.ψ t) = (w.A l * w.A k).mulVec (w.ψ t))
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH fails on three points.**
  - **Period:** The English says the period is "the order of the automaton's permutation." `Result` only says some period p > 0 exists, so the English claims more than the Lean does.
  - **The σx/σz sentence:** The English says the real state hides incompatibility "even when two recorded quantities are, as operators, the textbook incompatible pair σx and σz." No world satisfying the hypothesis can have that pair as pointer observables. Clause 2 makes every `A k` diagonal in the same orthonormal basis `b`, so all pointer observables commute as operators. The sentence describes a situation that cannot occur, and it makes the result sound much stronger than it is.
  - **Recurrence counterexample:** The "Why the hypothesis is needed" section admits the Lean witness only breaks the commutation part. The diag(1, e^{i}) recurrence counterexample appears only in the English and has no Lean proof.
- **FROM_WILD fails because both parts follow directly from how the hypothesis is written.**
  - **Commutation:** If all pointer observables share an eigenbasis, they commute as operators. Commuting on ψ(t) is weaker than that, so part 2 is a weakened restatement of clause 2. It doesn't depend on the claim that superpositions aren't real.
  - **Recurrence:** Clause 3 says ψ(t) is always a phase times one basis vector, and clause 1 says U permutes basis vectors up to phase. A permutation of a finite set has finite order (a standard fact about finite groups). Exact recurrence then follows immediately: the system is a finite deterministic system, and those are periodic. That is textbook, and it is a property of finite modelling. It is not a consequence of anything specific to 't Hooft's proposal.
  - **The hypothesis is never really tested:** The finite-dimensional `World` with an exact unitary U for each Planck step already contains the result, so the hypothesis is barely used.
- **NOVELTY: both facts are already in 't Hooft.**
  - **Periodicity:** In his framework, finite deterministic automata are periodic. His "cogwheel model" is exactly a periodic finite automaton.
  - **Commuting observables:** His "beables" are defined as operators that are diagonal in the ontological basis and commute with each other at all times. The book has a section titled "Beables, changeables and superimposables" (§12.3.1).
- **Searches:** I ran one search for 't Hooft's CA, cogwheel model, periodicity and commuting beables. It found the book and later papers that cite the cogwheel model. It returned only section headings, not the text of those sections. My novelty verdict rests on that plus my knowledge of the book.
- **Verdict:** Not worth keeping. The result restates the definitions plus the fact that a permutation of a finite set has finite order, and the English overstates it.

Sources:
- [arXiv:1405.1548 ,  The Cellular Automaton Interpretation of QM](https://arxiv.org/abs/1405.1548)
- [Springer book, FTP vol. 185](https://link.springer.com/10.1007/978-3-319-41285-6)
- [arXiv:2012.15187 ,  cogwheel model section](https://arxiv.org/pdf/2012.15187)
- [arXiv:1207.3612 ,  't Hooft, CA ↔ QFT mapping](https://arxiv.org/abs/1207.3612v2)
