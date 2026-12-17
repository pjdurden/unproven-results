# Under the hypothesis, pointer records at all times commute and the present state fixes every one of them

- Hypothesis: #8 Universe as a cellular automaton ([file](../../hypotheses/008-universe-as-a-cellular-automaton.md), [Lean](../../formal/H008.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [008-under-the-hypothesis-pointer-records-at-all-times-commute-an-try3.lean](008-under-the-hypothesis-pointer-records-at-all-times-commute-an-try3.lean)

## Result
Take a pointer observable A_k and run it forward s ticks in the Heisenberg picture: A_k(s) = (U†)^s A_k U^s. If the hypothesis holds, two things follow:

1. **Records commute at all times.** For any pointers k and l and any ticks s and t, A_k(s) and A_l(t) commute. So no uncertainty relation links a pointer reading at one time with a pointer reading at any other time.
2. **The present state is sharp for the whole record history.** At every tick t, the actual state ψ(t) is an exact eigenvector of every A_k(s), for every k and every s. The state at one instant therefore gives a definite, dispersion-free value to every macroscopic record, past or future.

Ordinary quantum mechanics guarantees neither. Pointer readings taken at different times generally do not commute, even when each one is sharp at its own moment.

## How it follows from the hypothesis
1. **One time step keeps the ontological basis as eigenvectors** (`conj_eig`). Unitarity gives U†U = 1. Write U b_i = c b_{σ(i)}. Applying U† gives c·U† b_{σ(i)} = b_i. Suppose b_{σ(i)} is an eigenvector of M with eigenvalue μ. Then U†MU b_i = c μ U† b_{σ(i)} = μ b_i. This step uses clause 1 (deterministic permutation dynamics with phases) and unitarity.
2. **The same holds for any number of ticks** (`pow_eig`). This is an induction on s, using (U†)^{s+1} A U^{s+1} = U†((U†)^s A U^s)U. Clause 2 (pointer observables are definite on the b_i) is the base case. So every b_i is an eigenvector of every A_k(s).
3. **The ontological states span the space** (`ext_onb`). Put the b_i as the columns of a matrix B. Orthonormality gives B†B = 1. Taking determinants shows that det B is a unit, so B is invertible and its inverse is B†, which gives BB† = 1. So two matrices that agree on every b_i are equal.
4. **Commutation** (`comm_of_eig`). Every b_i is an eigenvector of both A_k(s) and A_l(t). So A_k(s)A_l(t) b_i = A_l(t)A_k(s) b_i for every i. Step 3 then makes the two products equal.
5. **Sharpness of the actual state.** Clause 3 gives ψ(t) = c·b_i. By step 2, A_k(s) ψ(t) = c μ b_i = μ ψ(t).

## Why the hypothesis is needed
Take a qubit with trivial dynamics U = 1, the single pointer observable Pauli-X, and the actual state (1, 0). This state is not an eigenvector of Pauli-X, because Pauli-X sends (1, 0) to (0, 1). So even at s = t = 0, the actual state does not give the pointer a definite value. The second part of `Result` fails, and `needs` proves this.

```lean
/-- A pointer observable in the Heisenberg picture, evolved forward by `s` elementary ticks. -/
def heis (w : World) (k : Fin w.m) (s : ℕ) : Matrix (Fin w.n) (Fin w.n) ℂ :=
  (Matrix.conjTranspose w.U) ^ s * w.A k * w.U ^ s

/-- The record history is jointly sharp: pointer observables at any two times commute, and
the actual state at any time is a simultaneous eigenstate of every pointer at every time. -/
def Result (w : World) : Prop :=
  (∀ (k l : Fin w.m) (s t : ℕ), heis w k s * heis w l t = heis w l t * heis w k s) ∧
  (∀ (k : Fin w.m) (s t : ℕ), ∃ μ : ℂ, (heis w k s).mulVec (w.ψ t) = μ • w.ψ t)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** Both parts of `Result` match the English claim: Heisenberg-picture pointers commute for any two times s and t, and ψ(t) is an eigenvector of every A_k(s). Two small points. First, s ranges over ℕ only, so "past or future" means earlier or later ticks counted from 0, not backward evolution. Second, "no uncertainty relation links…" and "ordinary QM guarantees neither" are commentary and add no formal content. Neither point overclaims.
- **From the wild part.** No. The result is a restatement of the hypothesis followed by elementary linear algebra.
  - Clauses 1 and 2 say the pointers are diagonal in a basis that U permutes with phases. Conjugating a diagonal operator by a monomial unitary gives another diagonal operator in the same basis. So every A_k(s) is diagonal in b, and all of them commute. That is textbook simultaneous diagonalisation.
  - The sharpness part is clause 3 plus the same fact: ψ(t) is a phase times some b_i, and b_i is an eigenvector of every A_k(s). It adds almost nothing beyond what the hypothesis already says.
  - The "why the hypothesis is needed" example (Pauli-X with state (1,0)) only shows that clause 3 or clause 2 fails. It does not separate the wild content from the modelling assumptions.
- **Novelty.** Known, and in fact definitional. 't Hooft defines beables as operators that commute at all times, [B_i(t), B_j(t′)] = 0. He defines the ontological basis as their joint eigenbasis and makes the evolution a permutation of that basis. Saying that pointers are beables, and that the ontic state is an eigenstate of every beable at every time, is the starting point of the Cellular Automaton Interpretation (CAI), not a consequence derived from it.
- **Search:** "'t Hooft cellular automaton interpretation beables commute at all times ontological basis permutation".
  - [arXiv:1405.1548](https://www.arxiv.org/pdf/1405.1548v1): the CAI book, which defines beables and ontological states.
  - ['t Hooft, CAI axioms (Sendai 2015)](https://www.tfc.tohoku.ac.jp/wp-content/uploads/2015/04/CAI_axioms_2015_Sendai.pdf): slides stating [B_i(t), B_j(t′)] = 0 for all t, t′ as the definition of beables.
  - [arXiv:2107.14191](https://arxiv.org/pdf/2107.14191.pdf): "Ontology in quantum mechanics", with permutation-group evolution of basis states.
  - [arXiv:2005.06374](https://arxiv.org/pdf/2005.06374v1).
- **Verdict:** Not worth keeping. It is a near-tautological repackaging of the CAI definitions.
