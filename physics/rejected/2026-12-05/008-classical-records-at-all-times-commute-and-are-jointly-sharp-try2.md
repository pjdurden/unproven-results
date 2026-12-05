# Classical records at all times commute and are jointly sharp in the actual state

- Hypothesis: #8 Universe as a cellular automaton ([file](../../hypotheses/008-universe-as-a-cellular-automaton.md), [Lean](../../formal/H008.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [008-classical-records-at-all-times-commute-and-are-jointly-sharp-try2.lean](008-classical-records-at-all-times-commute-and-are-jointly-sharp-try2.lean)

## Result

Write A_k(t) = (U†)^t A_k U^t for pointer observable k in the Heisenberg picture after t Planck ticks. If the hypothesis holds, then for every pair of pointer observables k and l and all times s, t and t':

1. **Records have no uncertainty relations, even across time.** A_k(s) and A_l(t) commute as operators. Ordinary quantum mechanics allows the opposite: the same quantity at two times, or two different records, can fail to commute. A free particle's x(0) and x(t) are the standard example. Here, every pointer observable can be measured together with every other pointer observable at every other time.
2. **Every record is sharp in the actual state.** At every time t', the actual state ψ(t') is an eigenvector of A_k(s). So every pointer quantity, at any past or future tick, has a definite value in the actual state of the universe at any tick. Its quantum variance is zero.

## How it follows from the hypothesis

1. **The ontological vectors span the space.** Put the vectors b_i into the columns of a matrix B. Orthonormality gives B†B = 1. Because B is square, BB† = 1 as well. So if a matrix X sends every b_i to 0, then XB = 0, and X = XBB† = 0 (`eq_zero_of_kills_basis`).
2. **A shared eigenbasis forces commutation.** Suppose every b_i is an eigenvector of both M and N. Then (MN − NM) b_i = (νμ − μν) b_i = 0 for every i. By step 1, MN = NM (`commute_of_common_eigen`).
3. **One Heisenberg step keeps the ontological eigenbasis.** Determinism gives U b_i = c b_{σ i}. Definiteness gives M b_{σ i} = μ b_{σ i}. So U†MU b_i = U†M(c b_{σ i}) = μ U†(c b_{σ i}) = μ U†U b_i = μ b_i (`eigen_conj`).
4. **Every Heisenberg pointer observable keeps it.** Induction on t using step 3 shows that each b_i is an eigenvector of A_k(t) for every t. The base case t = 0 is the definiteness clause (`heis_eigen`).
5. **Part 1 of the result.** Apply step 2 to A_k(s) and A_l(t).
6. **Part 2 of the result.** The no-superposition clause gives ψ(t') = c b_i. By step 4, A_k(s) ψ(t') = c μ b_i = μ ψ(t').

## Why the hypothesis is needed

Take a qubit with U = 1 and two pointer observables, Pauli X and Pauli Z. Both are valid Hermitian observables in an ordinary quantum world. At s = t = 0, the (0,1) entry of XZ is −1 and the same entry of ZX is +1. So XZ ≠ ZX, and part 1 fails (`needs`). The commutation in steps 2 to 5 depends on the determinism and definiteness clauses. Without them, complementary records like X and Z are allowed.

```lean
/-- Heisenberg-picture pointer observable `A k` after `t` Planck ticks: `(U†)^t A_k U^t`. -/
def heis (w : World) (k : Fin w.m) (t : ℕ) : Matrix (Fin w.n) (Fin w.n) ℂ :=
  (star w.U) ^ t * w.A k * w.U ^ t

/-- All pointer observables at all times commute, and the actual state at any time is a
joint eigenvector of every pointer observable at every time. -/
def Result (w : World) : Prop :=
  (∀ (k l : Fin w.m) (s t : ℕ), Commute (heis w k s) (heis w l t)) ∧
  (∀ (k : Fin w.m) (s t : ℕ), ∃ μ : ℂ, (heis w k s).mulVec (w.ψ t) = μ • w.ψ t)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English matches `Result`: A_k(s) and A_l(t) commute for all k, l, s, t, and ψ(t') is an eigenvector of A_k(s) for all k, s, t'. Lines like "ordinary QM allows the opposite" and "can be measured together" are commentary and claim nothing extra.
- **Not from the wild part.** The result just restates the hypothesis.
  - **Part 1 uses no wild clause.** Clauses 1 and 2 say every A_k is diagonal in basis b, and U is a permutation in b with phases attached. So (U†)^t A_k U^t is diagonal in b too, and diagonal matrices commute. That is simultaneous diagonalisation, a standard linear algebra fact. Part 1 never uses the "no superposition" clause. And diagonal matrices on an ontological basis are already allowed in ordinary QM. The `needs` counterexample (X and Z) only shows the hypothesis forbids complementary pointer observables. It doesn't show anything surprising follows from it.
  - **Part 2 uses the wild clause only trivially.** The hypothesis already says ψ(t') = c·b_i. Combined with Part 1's eigenbasis fact, the eigenvector claim follows in one step.
- **Known.** This is 't Hooft's own definition. In the CAI, a "beable" is an operator B_i(t) with [B_i(t), B_j(t')] = 0 for all t, t'. Its eigenstates form the ontological basis, and the ontological states evolve by permutation. Elze (arXiv:1711.00324) adds that operators diagonal on the ontological states are beables. So the Result says the pointer observables are beables, which is assumed or defined throughout 't Hooft's framework. A finite-dimensional proof checked in Lean adds nothing new to the physics.
- **Verdict:** not worth keeping. It's a near-tautology and a known part of the definition.
- **Search:** "'t Hooft beables commute at all times ontological basis cellular automaton interpretation". Sources:
  - [arXiv:1405.1548](https://www.arxiv.org/pdf/1405.1548v1)
  - [CAI axioms, Sendai 2015 slides](https://www.tfc.tohoku.ac.jp/wp-content/uploads/2015/04/CAI_axioms_2015_Sendai.pdf)
  - [arXiv:2005.06374](https://www.arxiv.org/pdf/2005.06374)
  - [arXiv:1711.00324 (Elze)](https://www.arxiv.org/pdf/1711.00324)
  - [arXiv:1811.10992](https://arxiv.org/pdf/1811.10992)
