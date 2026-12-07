# Under the automaton hypothesis, any two pointer observables commute, at the same or at different Planck ticks

- Hypothesis: #8 Universe as a cellular automaton ([file](../../hypotheses/008-universe-as-a-cellular-automaton.md), [Lean](../../formal/H008.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [008-under-the-automaton-hypothesis-any-two-pointer-observables-c-try3.lean](008-under-the-automaton-hypothesis-any-two-pointer-observables-c-try3.lean)

## Result

Write A_k(t) = (U^t)† A_k U^t for pointer observable k in the Heisenberg picture after t Planck ticks. If the hypothesis holds, then for all pointer observables k, l and all times t, s:

A_k(t) A_l(s) = A_l(s) A_k(t).

All macroscopic records commute with one another, whether they are read at the same tick or at different ticks. So no Robertson/Heisenberg uncertainty relation can hold between two classically recorded quantities, and reading one record cannot disturb the statistics of any record taken earlier or later.

This rules out much of ordinary physics as a description of pointer data. A free particle whose position is a pointer quantity has [x(t), x(0)] = -iħt/m ≠ 0, so it is excluded. Two pointers that fail to commute at a single instant, such as σ_x and σ_z, are excluded as well. The actual state ψ plays no role: this is a statement about operators, and it holds for every initial state.

## How it follows from the hypothesis

1. **The ontological basis is complete** (`eq_of_onb`). Put the vectors b_i into the rows of a matrix M. Orthonormality gives M M† = 1. M has a right inverse, so it is invertible and M† M = 1. Transposing gives Mᵀ (M†)ᵀ = 1. So if two matrices X and Y agree on every b_i, then X Mᵀ = Y Mᵀ, and therefore X = Y.
2. **Repeated steps map ontological states to ontological states** (`pow_perm`). By induction on t, U^t b_i = c · b_j for some j and some scalar c. Each step uses the deterministic-permutation clause.
3. **U^t is unitary** (`unitary_pow`): (U^t)† U^t = 1, because the unitary group is closed under powers.
4. **Every ontological state is an eigenvector of every A_k(t)** (`heis_eigen`). Write U^t b_i = c b_j. The definite-pointer clause gives A_k b_j = μ b_j, so A_k U^t b_i = μ U^t b_i. Applying (U^t)† and using step 3 gives A_k(t) b_i = μ b_i.
5. **Commutation** (`main`). Using step 4 twice, A_k(t) A_l(s) b_i = νμ b_i = A_l(s) A_k(t) b_i for every i. Step 1 turns this into equality of the two matrices.

## Why the hypothesis is needed

The `World` structure alone allows any family of Hermitian pointer observables. Take n = 2, U = 1, and the two pointers σ_x and σ_z. At t = s = 0 the (0,1) entry of σ_x σ_z is -1 and the same entry of σ_z σ_x is +1, so the Result fails (`needs`). Two clauses of the hypothesis do the work: the permutation dynamics, and the requirement that pointer values be definite on ontological states. Together they force every pointer observable, at every time, to be diagonal in one fixed basis. Ordinary quantum mechanics has no such requirement.

```lean
/-- Pointer observable `k` in the Heisenberg picture after `t` Planck ticks. -/
def heis (w : World) (k : Fin w.m) (t : ℕ) : Matrix (Fin w.n) (Fin w.n) ℂ :=
  (w.U ^ t).conjTranspose * w.A k * w.U ^ t

/-- Any two pointer observables commute, at equal or unequal times. -/
def Result (w : World) : Prop :=
  ∀ k l : Fin w.m, ∀ t s : ℕ, heis w k t * heis w l s = heis w l s * heis w k t
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
**MATCH.** The core sentence matches `Result`: for all k, l, t, s, (U^t)†A_kU^t and (U^s)†A_lU^s commute. The English then claims more than that.
- It says "Reading one record cannot disturb the statistics of any record taken earlier or later." That is a claim about measurement disturbance, and nothing about measurement is formalised. `Result` only states that matrices commute.
- It says a free particle with [x(t), x(0)] = −iħt/m "is excluded." The model only allows finite n (ℂ^n), where no x/p pair with a canonical commutator exists. That example is outside the formal setting, so the theorem says nothing about it.
- "No Robertson/Heisenberg uncertainty relation can hold" is loose wording. The Robertson lower bound becomes trivially zero, but the relation itself still holds.

Under the "no more" rule, this fails.

**FROM_WILD.**
- **The wild clause is never used.** The wild part of the hypothesis is clause 3: the real state ψ(t) is never a superposition. The writeup itself says "The actual state ψ plays no role." The proof uses only clauses 1, 2 and 4.
- **The clauses it does use already contain the result.** Clauses 2 and 4 say there is an orthonormal basis that U permutes up to phases and that diagonalises every A_k. That makes every U^t a phase-permutation matrix in that basis, so each (U^t)†A_kU^t is diagonal there. Diagonal matrices commute.
- **So the "Result" just unpacks the definitions.** It is the basic fact that operators diagonal in one common basis commute, applied to the definition of beables. That is the unwild "ontological basis exists" part of the hypothesis, not the "superposition never exists" part.
- **`needs` (σ_x, σ_z) adds nothing.** It only shows that two operators that don't commute fail to commute.

**NOVELTY.** This is 't Hooft's definition of beables, not a consequence of his hypothesis. In arXiv:1405.1548 he defines beables as operators with [B_i(t), B_j(t′)] = 0 for all t, t′. He uses the hydrogen atom to show that x and p are not beables because [x(t), x(t′)] ≠ 0, which is the same argument as this writeup's free-particle "consequence." The 2015 Sendai slides state the same axiom. So the "Result" is the standard definition from the cited source, turned around and presented as a derived consequence.
Search: "'t Hooft beables commute at all times cellular automaton [O(t), O(t')] = 0".

**Verdict:** don't keep it. The English overclaims, it never uses the wild clause, and it restates the source's own definition of beables.

Sources:
- [arXiv:1405.1548 (CAI book)](https://arxiv.org/pdf/1405.1548)
- [ar5iv HTML of 1405.1548](https://ar5iv.labs.arxiv.org/html/1405.1548)
- [CAI axioms, Sendai 2015 slides](https://www.tfc.tohoku.ac.jp/wp-content/uploads/2015/04/CAI_axioms_2015_Sendai.pdf)
- [QM Bergen 2021 talk](https://indico.cern.ch/event/868021/contributions/4615565/attachments/2362885/4033937/QM_Bergen_2021.pdf)
- [Springer book PDF](https://rd.springer.com/content/pdf/10.1007/978-3-319-41285-6.pdf)
