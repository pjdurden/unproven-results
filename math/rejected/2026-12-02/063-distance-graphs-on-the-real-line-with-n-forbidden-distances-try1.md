# Distance graphs on the real line with n forbidden distances can be colored with n+1 colors

- Hypothesis: #63 Lonely runner conjecture ([file](../../hypotheses/063-lonely-runner-conjecture.md), [Lean](../../formal/H063.lean))
- Date: 2026-12-02
- Status: REJECTED
- Lean: [063-distance-graphs-on-the-real-line-with-n-forbidden-distances-try1.lean](063-distance-graphs-on-the-real-line-with-n-forbidden-distances-try1.lean)

## Result

Let D be any finite set of positive real numbers, with n = |D| elements. Then the real line can be colored with n+1 colors so that no two points whose distance lies in D get the same color. Put another way, the distance graph G(ℝ, D) has chromatic number at most |D|+1.

The bound cannot be improved: for D = {1, 2, ..., n} the points 0, 1, ..., n are pairwise adjacent, so they need n+1 different colors.

## How it follows from the hypothesis

1. Let n = |D| and list D as d_1, ..., d_n. Take n+1 runners with speeds 0, d_1, ..., d_n. These speeds are pairwise distinct because the d_j are distinct and all positive, so none of them is 0. In Lean this is `Fin.cons 0 (D.equivFin.symm ·)`, and injectivity comes from `Fin.cons_injective_iff`.
2. Apply the hypothesis with k = n+1 to the stationary runner. This gives a time t such that, for every d in D, the circle norm satisfies ‖t·d mod 1‖ ≥ 1/(n+1). To see this, rewrite the distance between runner 0 and the runner with speed d as the norm of t·d in ℝ/ℤ (lemma `key`).
3. Color each x in ℝ by c(x) = ⌊(n+1)·frac(t·x)⌋. This value lies in {0, ..., n}, because (n+1)·frac(t·x) < n+1 (lemma `hlt`).
4. Lemma `floor_close`: if c(x) = c(y), then the numbers (n+1)·frac(tx) and (n+1)·frac(ty) lie in the same unit interval [m, m+1). So |frac(tx) - frac(ty)| < 1/(n+1). The circle norm of t(x-y) is |t(x-y) - round(t(x-y))|. By `round_le` this is at most the distance from t(x-y) to the integer ⌊tx⌋-⌊ty⌋, and that distance is exactly |frac(tx) - frac(ty)| < 1/(n+1).
5. Suppose |x-y| = d is in D. Either d = x-y or d = y-x. In each case step 4, applied in the matching order, gives ‖t·d mod 1‖ < 1/(n+1). This contradicts step 2, so c(x) ≠ c(y).

## Why the hypothesis is needed

Without the lonely runner property, coloring greedily along the line only guarantees 2|D|+1 colors, because each point has 2|D| neighbours. The bound |D|+1 is known only when |D| is small. In general it is open, and it is a standard consequence of the lonely runner conjecture. The whole coloring depends on a single time t at which every speed d in D keeps its distance at least 1/(|D|+1) from 0 in ℝ/ℤ. That uniform loneliness is exactly the content of the conjecture for |D|+1 runners, one of them stationary.

```lean
/-- For every finite set `D` of positive reals, the real line admits a coloring with
`|D| + 1` colors in which any two points at a distance belonging to `D` get different
colors: the distance graph `G(ℝ, D)` has chromatic number at most `|D| + 1`. -/
def Result : Prop :=
  ∀ (D : Finset ℝ), (∀ d ∈ D, 0 < d) →
    ∃ c : ℝ → Fin (D.card + 1), ∀ x y : ℝ, |x - y| ∈ D → c x ≠ c y
```

## Check report (separate AI call)
Lean proves the result WITHOUT the hypothesis, so it does not come from it
