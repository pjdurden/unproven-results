# Every operator has an infinite orthonormal sequence on which all its powers are simultaneously triangular

- Hypothesis: #51 Invariant subspaces on Hilbert space always exist ([file](../../hypotheses/051-invariant-subspaces-on-hilbert-space-always-exist.md), [Lean](../../formal/H051.lean))
- Date: 2026-12-16
- Status: REJECTED
- Lean: [051-every-operator-has-an-infinite-orthonormal-sequence-on-which-try1.lean](051-every-operator-has-an-infinite-orthonormal-sequence-on-which-try1.lean)

## Result

Let T be any bounded operator on a separable infinite-dimensional complex Hilbert space H. Then there is an infinite orthonormal sequence e_0, e_1, e_2, ... in H such that one of the following holds:

- ⟨e_j, T^k e_i⟩ = 0 for all k and all i < j, or
- ⟨e_j, T^k e_i⟩ = 0 for all k and all j < i.

So the infinite matrices (⟨e_j, T^k e_i⟩), for k = 0, 1, 2, ..., are all triangular in the same direction, using one orthonormal sequence for every power of T. The statement mentions no invariant subspaces. The hypothesis supplies a single subspace per operator, while the conclusion gives an infinite orthonormal system controlling all powers at once.

## How it follows from the hypothesis

1. **Splitting.** For a closed subspace M, every x is m + (x - m) with m in M and x - m orthogonal to M (`decomp`).
2. **Interpolation.** Let M ≤ N be closed and T-invariant, with K = N ∩ M^⊥ infinite-dimensional. Let P be the orthogonal projection onto K, and apply the hypothesis to the compression P T restricted to K, not to T itself. This gives a nontrivial closed V in K. Then W = {x in N : Px in V} is closed, T-invariant, and strictly between M and N (`between`). Invariance holds because x - Px lies in M for x in N, T preserves M, and P kills M.
3. **Dichotomy.** Suppose every infinite-dimensional closed invariant subspace strictly contains another one. Starting from H, this gives an infinite strictly decreasing sequence of closed invariant subspaces.
4. **The other case.** Otherwise some infinite-dimensional closed invariant N has only finite-dimensional closed invariant subspaces strictly below it. Start from M = 0 and apply step 2 repeatedly. Each new W is finite-dimensional, so N ∩ W^⊥ is still infinite-dimensional and the process never stops. This gives an infinite strictly increasing sequence (`exists_chain`).
5. **Unit vectors in the gaps.** In each gap of the sequence, choose a unit vector in the larger subspace orthogonal to the smaller one (`unit_gap`).
6. **Triangularity.** Each subspace is invariant under every T^k. Hence T^k e_i stays in a subspace orthogonal to e_j whenever i and j are in the appropriate order. The case k = 0 gives orthonormality.

## Why the hypothesis is needed

The result implies the hypothesis, and this is proved as `reverse`. Given two nonzero vectors x, y with ⟨y, T^k x⟩ = 0 for all k, the set {z : ⟨y, T^k z⟩ = 0 for all k} is a closed T-invariant subspace. It contains x but not y, so it is nontrivial. A proof of the result without the hypothesis would therefore settle the invariant subspace problem for Hilbert space.

The difficulty lies in handling all powers together. For the single power k = 1, such a sequence can be built by choosing each new vector orthogonal to finitely many earlier ones, with no hypothesis at all.

```lean
/-- Every bounded operator on a separable infinite-dimensional complex Hilbert space has an
infinite orthonormal sequence on which all of its powers are simultaneously triangular,
in the same direction. -/
def Result : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H],
    ¬ FiniteDimensional ℂ H →
    ∀ T : H →L[ℂ] H,
      ∃ e : ℕ → H, Orthonormal ℂ e ∧
        ((∀ k i j : ℕ, i < j → inner ℂ (e j) ((T ^ k) (e i)) = 0) ∨
         (∀ k i j : ℕ, j < i → inner ℂ (e j) ((T ^ k) (e i)) = 0))
```

## Check report (separate AI call)
MATCH: YES

FROM_WILD: NO

NOVELTY: KNOWN

NOTES:

**MATCH**
- The headline and the two bullets say exactly what `Result` says. There is one infinite orthonormal sequence per operator, all powers k ≥ 0 are covered, and the triangular direction is the same for every k.
- The sequence is not claimed to be a basis. A reader could wrongly take "triangular" to mean that T itself is triangularized. Only the matrix of inner products ⟨e_j, T^k e_i⟩ is triangular, and the span of the e_i need not be invariant or dense.
- The remarks about `reverse` and the k = 1 case are commentary outside `Result`. Both are mathematically correct.

**FROM_WILD**
- The case for YES is real. The result is not provable from known mathematics, because it implies the hypothesis. The hypothesis is also used properly, on infinitely many compressions rather than one instance.
- I still answer NO, because the result is the hypothesis in other words:
  - Only e_0 and e_1 are needed to recover it. Nonzero x, y with ⟨y, T^k x⟩ = 0 for all k exist exactly when T has a nonzero non-cyclic vector, which is exactly when T has a nontrivial closed invariant subspace.
  - So the two-vector version of `Result` is the invariant subspace problem, written with vectors instead of subspaces.
  - Going from two vectors to infinitely many is the routine step of applying the hypothesis to the compression on a gap N ⊖ M. Choosing unit vectors in the gaps is bookkeeping.
- The claim that the statement "mentions no invariant subspaces" is therefore cosmetic. The submission's own `reverse` theorem proves the equivalence. No new consequence of the hypothesis is obtained.

**NOVELTY**
- I did not find the exact orthonormal-sequence wording in print. I answer KNOWN because a stronger statement is published and this one follows from it in a few lines.
- The source is "Hereditarily antisymmetric operator algebras", [arXiv 1902.09989](https://arxiv.org/pdf/1902.09989) ([HTML version](https://ar5iv.labs.arxiv.org/html/1902.09989)). Its introduction says of Theorem 8.4 that "if the invariant subspace problem for Hilbert space operators has a positive solution" then "every bounded operator can be put in upper triangular form". For the related Theorem 8.2, it explains upper triangular form as being contained in the nest algebra of some maximal nest.
- The search summary of that paper describes the same mechanism as steps 2–4 here. If a gap had dimension above 1, the compression to it would have a proper invariant subspace, which contradicts maximality.
- I read the introduction's statement of Theorem 8.4, but not its proof in Section 8, because the fetched text was cut off before that.
- My derivation of `Result` from that theorem:
  1. A maximal nest has gaps of dimension at most 1, so in infinite dimensions it is infinite.
  2. An infinite chain contains a strictly increasing or strictly decreasing infinite sequence.
  3. Unit vectors in successive differences give the e_i, and the two directions of the sequence give the two alternatives in `Result`.

**Status of the hypothesis**
- It is still unsettled. [Enflo's preprint](https://arxiv.org/pdf/2305.15442) claims a proof, but the [2025 Chalendar–Partington survey](https://arxiv.org/abs/2507.21834) says the Hilbert-space problem does not seem to be solved. See also [Wikipedia](https://en.wikipedia.org/wiki/Invariant_subspace_problem).

**Searches run**
1. The invariant subspace problem with triangularizability, maximal chains, and gaps of dimension one. This found arXiv 1902.09989.
2. The exact orthonormal-sequence formulation with all powers triangular. No match.
3. A positive answer implying infinite chains or lattices of invariant subspaces (Radjavi–Rosenthal). No direct match.

**Verdict:** not worth keeping. It is correct and honestly presented, but it is an equivalent reformulation of the hypothesis and a weaker corollary of a published conditional theorem.
