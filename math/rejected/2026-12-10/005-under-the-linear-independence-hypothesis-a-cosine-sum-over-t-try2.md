# Under the linear independence hypothesis, a cosine sum over two or more zeta zero ordinates reaches its maximum only at t = 0

- Hypothesis: #5 Linear independence of zeta zeros ([file](../../hypotheses/005-linear-independence-of-zeta-zeros.md), [Lean](../../formal/H005.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [005-under-the-linear-independence-hypothesis-a-cosine-sum-over-t-try2.lean](005-under-the-linear-independence-hypothesis-a-cosine-sum-over-t-try2.lean)

## Result
Take any finite set F of at least two positive ordinates of nontrivial zeta zeros. Then for every real t ≠ 0,

  Σ_{γ∈F} cos(γ t) < |F|.

The sum equals |F| at t = 0, so t = 0 is its only maximum point. Put t = log x. In the explicit formula for ψ(x), each zero adds an oscillation through cos(γ log x). The result says that at no x ≠ 1 do two or more of these waves all peak together. Without the hypothesis this can fail. If two ordinates satisfied γ₁/γ₂ = p/q, then t = 2πq/γ₂ would give the pair {γ₁, γ₂} a second peak.

## How it follows from the hypothesis
1. Each term satisfies cos(γt) ≤ 1, so the sum is at most |F|. Suppose the strict inequality fails. Then the sum equals |F|, so every term equals 1.
2. Choose two distinct ordinates a ≠ b in F. From cos(at) = 1 and cos(bt) = 1 there are integers m and n with at = 2πm and bt = 2πn.
3. Since a > 0 and t ≠ 0, m ≠ 0.
4. Then (n·a − m·b)·t = n·2πm − m·2πn = 0. Since t ≠ 0, n·a − m·b = 0.
5. Restrict the hypothesis's linearly independent family along the injective map Fin 2 → ordinates given by ![a, b]. This makes a and b ℚ-independent. Applying `LinearIndependent.pair_iff` with coefficients n and −m forces m = 0, which contradicts step 3.

## Why the hypothesis is needed
When |F| = 2, the result is equivalent to saying that no two distinct ordinates have a rational ratio. If γ₁ = (p/q)γ₂, then t = 2πq/γ₂ ≠ 0 gives cos(γ₁t) + cos(γ₂t) = 2. Whether two zeta ordinates can be commensurable is unknown, and Mathlib has no information about where the zeros lie. So the statement cannot be proved without assuming some independence of the ordinates. The proof uses the hypothesis on pairs of ordinates.

```lean
/-- For any finite set `F` of at least two positive zeta zero ordinates, the oscillation
`t ↦ ∑_{γ ∈ F} cos (γ t)` attains its maximal value `|F|` only at `t = 0`. -/
def Result : Prop :=
  ∀ F : Finset ℝ, (↑F : Set ℝ) ⊆ zetaZeroOrdinates → 2 ≤ F.card →
    ∀ t : ℝ, t ≠ 0 → ∑ γ ∈ F, Real.cos (γ * t) < (F.card : ℝ)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: Recommendation: don't keep this.

- **Match.** The English statement says the same thing as `Result`. For any finite set F of at least two positive zero ordinates and any t ≠ 0, the sum Σcos(γt) is strictly less than |F|. The English says this exactly and claims nothing more.
- **Does it rest on the wild part? No.** `Result` is just a restatement of a very weak special case of LI (linear independence over ℚ), namely that no two zero ordinates have a rational ratio. The writeup admits this when it says that for |F| = 2 the result "is equivalent to saying that no two distinct ordinates have a rational ratio." The general case for |F| ≥ 2 reduces straight to one pair. So the proof uses only two-element independence, with integer coefficients (n, −m). None of LI's real strength is used: no independence among three or more ordinates, no Kronecker or density argument, and no link to Ingham's result that M(x)/√x is unbounded or to the explicit formula. The comment about cos(γ log x) in ψ(x) is decoration, because `Result` says nothing about ψ, M, or how large the oscillations get.
- **Novelty.** Pairwise incommensurability is the textbook first consequence of LI. That all the cosines in a finite sum equal 1 together only at t = 0 is the elementary fact behind every Kronecker-style use of LI, as in Ingham, Montgomery, Rubinstein–Sarnak and Wintner. I didn't find this exact statement written down anywhere, but it is trivial folklore and not a contribution. Searched "linear independence hypothesis zeta zeros ordinates ratio irrational Ingham Kronecker cos(γ log x)". Relevant hits:
  - [Linear relations of zeroes of the zeta-function (arXiv 1209.3843)](https://ar5iv.labs.arxiv.org/html/1209.3843)
  - [Effective LI conjecture, arXiv 2311.04860](https://arxiv.org/pdf/2311.04860)
  - [Kowalski, large sieve and independence of zeros, arXiv 0807.2118](https://arxiv.org/pdf/0807.2118)
  - [arXiv 2603.00301](https://arxiv.org/pdf/2603.00301)
  - [UBC slides (Martin)](https://personal.math.ubc.ca/~gerg/slides/Toronto-7Oct11.pdf)
