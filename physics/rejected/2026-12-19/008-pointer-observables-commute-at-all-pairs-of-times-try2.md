# Pointer observables commute at all pairs of times

- Hypothesis: #8 Universe as a cellular automaton ([file](../../hypotheses/008-universe-as-a-cellular-automaton.md), [Lean](../../formal/H008.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [008-pointer-observables-commute-at-all-pairs-of-times-try2.lean](008-pointer-observables-commute-at-all-pairs-of-times-try2.lean)

## Result
Take a World that satisfies the hypothesis. Write A_k(t) = (U^t)† A_k U^t for pointer observable k in the Heisenberg picture after t Planck ticks. Then any two of these commute, at any two times:

A_k(s) A_l(t) = A_l(t) A_k(s) for all k, l, s, t.

So no uncertainty relation links two macroscopic records, whether they are taken at the same tick or at different ticks. Measuring one pointer quantity at one time cannot disturb the statistics of another pointer quantity at a later time. This property is called non-invasive measurability, and it is what Leggett-Garg tests probe. In ordinary quantum mechanics it fails in general, even for a single observable at two times.

## How it follows from the hypothesis
1. Repeat the deterministic step (clause 1) t times. This gives U^t b_i = c · b_{σ^t(i)} for some scalar c, for every t and i (`pow_mulVec_basis`).
2. U is unitary, so U^t is unitary and (U^t)† U^t = 1 (`star_pow_mul_pow`).
3. Combine step 1, clause 2 (A_k b_j = μ b_j) and step 2: A_k(t) b_i = (U^t)† A_k (c b_j) = μ (U^t)†(c b_j) = μ b_i. So every ontological state is an eigenvector of every Heisenberg-picture pointer observable, at every time (`heis_eigen`).
4. Put the orthonormal vectors b_i in the columns of a square matrix B. Then B†B = 1, and so BB† = 1 as well. So any matrix that sends every b_i to 0 is zero (`zero_of_basis`).
5. Take two matrices with a common eigenbasis b. Their commutator sends every b_i to (μν - νμ) b_i = 0, so by step 4 the commutator vanishes (`commute_of_common_eigenbasis`).
6. Apply step 5 to A_k(s) and A_l(t) (`main`).

## Why the hypothesis is needed
In a generic World nothing forces pointer observables to commute. The counterexample `needs` takes n = 2, U = 1, and the Pauli X and Pauli Z matrices as pointer observables. At s = t = 0, the (0,1) entry of XZ is -1 and the same entry of ZX is 1, so the Result fails.

The proof uses two parts of the hypothesis together:
- **Determinism:** σ keeps the ontological basis fixed as a set over time.
- **Definite pointer values:** every pointer observable is diagonal in an orthonormal ontological basis.

Without determinism, A_k(t) would rotate out of the common eigenbasis, and observables at different times would in general fail to commute.

```lean
/-- The Heisenberg-picture version of observable `A` after `t` Planck ticks. -/
def heis (w : World) (t : ℕ) (A : Matrix (Fin w.n) (Fin w.n) ℂ) :
    Matrix (Fin w.n) (Fin w.n) ℂ :=
  star (w.U ^ t) * A * w.U ^ t

/-- All pointer observables, taken at any two times, commute. -/
def Result (w : World) : Prop :=
  ∀ k l : Fin w.m, ∀ s t : ℕ,
    heis w s (w.A k) * heis w t (w.A l) = heis w t (w.A l) * heis w s (w.A k)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The displayed formula A_k(s)A_l(t) = A_l(t)A_k(s) for all k, l, s, t is exactly what `Result` states. The English adds some physics reading: no uncertainty relation between records, non-invasive measurability, and the Leggett-Garg connection. That reading is a fair consequence of operators commuting at different times under closed unitary evolution. It is interpretation, not a stronger formal claim. I'm treating it as acceptable, but only just.
- **FROM_WILD:** NO. The part of the hypothesis that makes it wild is clause 3: the real state ψ(t) is never a superposition. The proof never uses clause 3; even the English proof sketch cites only determinism and definite pointer values. What it does use is clauses 1 and 2: U permutes an orthonormal basis (up to phases), and every A_k is diagonal in that basis. From those, the result is basic linear algebra. A diagonal matrix conjugated by a phase-permutation matrix is still diagonal, and diagonal matrices commute. Worse, clauses 1 and 2 together are just 't Hooft's definition of beables. He defines beables as operators with [B_i(t), B_j(t′)] = 0 at all times, whose shared eigenstates form the ontic basis that the automaton permutes. So the Result re-derives the definition the hypothesis was built on. It is a restatement, not a consequence of anything new. Elze (2017) says the same thing directly: operators diagonal on the ontic states of a permutation automaton are beables. The counterexample `needs` only shows that a generic World lacks this structure, which nobody disputes. It doesn't make the result depend on "superposition never exists".
- **NOVELTY:** KNOWN. Commutation at all times is the defining property of beables in the Cellular Automaton Interpretation (arXiv:1405.1548, ch. 2; and 't Hooft's CAI axioms slides).
- **Search:** "'t Hooft cellular automaton interpretation beables commute at all times ontological basis".
- **Sources:** [arXiv:1405.1548](https://www.arxiv.org/pdf/1405.1548v1); ['t Hooft, CAI axioms 2015 Sendai slides](https://www.tfc.tohoku.ac.jp/wp-content/uploads/2015/04/CAI_axioms_2015_Sendai.pdf); [Elze, arXiv:1711.00324](https://www.arxiv.org/pdf/1711.00324); [arXiv:1811.10992](https://arxiv.org/pdf/1811.10992).
- **Verdict:** Not worth keeping. It is a definitional tautology of the CAI, it doesn't use the wild claim, and it is already in the literature.
