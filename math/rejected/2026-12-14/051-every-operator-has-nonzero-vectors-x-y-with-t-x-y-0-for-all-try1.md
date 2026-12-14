# Every operator has nonzero vectors x, y with ⟪Tⁿx, y⟫ = 0 for all n

- Hypothesis: #51 Invariant subspaces on Hilbert space always exist ([file](../../hypotheses/051-invariant-subspaces-on-hilbert-space-always-exist.md), [Lean](../../formal/H051.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [051-every-operator-has-nonzero-vectors-x-y-with-t-x-y-0-for-all-try1.lean](051-every-operator-has-nonzero-vectors-x-y-with-t-x-y-0-for-all-try1.lean)

## Result
Let H be a separable, infinite-dimensional complex Hilbert space and T a bounded linear operator on H. Then there are nonzero vectors x and y in H such that every one of the numbers ⟪Tⁿx, y⟫ (n = 0, 1, 2, ...) is zero. Put another way, the vectors x, Tx, T²x, ... all lie in the closed hyperplane orthogonal to some fixed nonzero vector. So their linear span is not dense, and no operator of this kind is cyclic at every nonzero vector.

## How it follows from the hypothesis
1. Apply the hypothesis to T. This gives a closed subspace V with V ≠ {0}, V ≠ H and T(V) ⊆ V.
2. V is a closed subspace of a complete space, so V is complete. This means V has an orthogonal projection.
3. V ≠ {0}, so we can pick a nonzero x in V.
4. V is complete and V ≠ H, so its orthogonal complement V^⊥ is not {0}. This holds because V^⊥ = {0} exactly when V = H. Pick a nonzero y in V^⊥.
5. By induction on n, Tⁿx is in V. The case n = 0 is x itself, and Tⁿ⁺¹x = T(Tⁿx) stays in V because V is T-invariant.
6. Each Tⁿx is in V and y is in V^⊥, so ⟪Tⁿx, y⟫ = 0 for every n.

## Why the hypothesis is needed
The statement implies the hypothesis. Given x and y, take the closure of the span of {Tⁿx}. That subspace is closed and T-invariant, contains x ≠ 0, and is orthogonal to y ≠ 0, so it is a nontrivial closed invariant subspace. Proving the Result without the hypothesis would therefore settle the invariant subspace problem for Hilbert space, which is still open. Separability and infinite dimension are both used in that equivalence: the hypothesis is the only source of a proper nonzero invariant subspace, and the orthogonal geometry of Hilbert space turns it into the vanishing of a whole sequence of matrix coefficients.

```lean
open scoped InnerProductSpace

/-- Every bounded operator on a separable infinite-dimensional complex Hilbert space
admits nonzero vectors `x`, `y` such that all the moments `⟪T^n x, y⟫` vanish. -/
def Result : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H],
    ¬ FiniteDimensional ℂ H →
    ∀ T : H →L[ℂ] H,
      ∃ x y : H, x ≠ 0 ∧ y ≠ 0 ∧ ∀ n : ℕ, ⟪(T ^ n) x, y⟫_ℂ = 0
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English says the same thing as the Lean `Result`: a separable, infinite-dimensional complex Hilbert space H, any bounded T, and nonzero x and y with ⟪Tⁿx, y⟫ = 0 for every n ≥ 0. The extra wording ("span not dense", "not cyclic at every nonzero vector") is a correct paraphrase of the same condition and adds no new claim.
- **FROM_WILD:** `Result` is just the invariant subspace problem restated, so it is not a consequence of the hypothesis. The write-up's own "Why the hypothesis is needed" section proves Result ⇒ Hypothesis: take the closed span of {Tⁿx}, which is invariant and orthogonal to y. Combined with the trivial direction, that makes the two statements equivalent. The step from hypothesis to result is only "take an invariant V, then pick x ∈ V and y ∈ V^⊥", which is routine. The fact that every nonzero vector is cyclic exactly when there is no nontrivial closed invariant subspace is a standard textbook equivalence. The orthogonal-vector version is the Hilbert-space wording of "x is not cyclic". Nothing new follows from the wild part; the hypothesis has only been renamed.
- **NOVELTY:** The equivalence between having no invariant subspace and every nonzero vector being cyclic is standard and is what the Banach-space counterexamples are built on (Enflo; Read's operator on ℓ¹, where every nonzero vector is cyclic). See [Wikipedia: Invariant subspace problem](https://en.wikipedia.org/wiki/Invariant_subspace_problem) and the [Rosenblum operators I paper](https://arxiv.org/pdf/2506.15270), which states it as a proposition. My search did not find the exact orthogonal-to-the-orbit wording in a source. Getting from there to that wording is one step of Hilbert-space geometry (my own reasoning), so I'm calling it known.
- **Verdict:** Don't keep it. It is a tautological reformulation of the hypothesis.

Sources:
- [Invariant subspace problem (Wikipedia)](https://en.wikipedia.org/wiki/Invariant_subspace_problem)
- [Enflo, arXiv 2305.15442](https://arxiv.org/pdf/2305.15442.pdf)
- [The invariant subspace problem and Rosenblum operators I](https://arxiv.org/pdf/2506.15270)
- [The invariant subspace problem and Rosenblum operators II](https://arxiv.org/pdf/2610.11202)
