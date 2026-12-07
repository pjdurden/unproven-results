# Lonely runner implies that the real line can be (n+1)-coloured avoiding any n given distances

- Hypothesis: #63 Lonely runner conjecture ([file](../../hypotheses/063-lonely-runner-conjecture.md), [Lean](../../formal/H063.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [063-lonely-runner-implies-that-the-real-line-can-be-n-1-coloured-try2.lean](063-lonely-runner-implies-that-the-real-line-can-be-n-1-coloured-try2.lean)

## Result
Fix any n distinct nonzero real numbers D₁,…,Dₙ. Then the real line can be coloured with n+1 colours so that two points never share a colour when they differ by one of the Dᵢ. In graph terms, the distance graph on ℝ (and therefore on ℤ) with n forbidden distances has chromatic number at most n+1.

Greedy colouring of these graphs gives only 2n+1 colours, since every vertex has degree 2n. Without the hypothesis, the bound n+1 is not known in general.

## How it follows from the hypothesis
1. Take n+1 runners with speeds 0, D₁, …, Dₙ, encoded as `Fin.cons 0 D`. These speeds are pairwise distinct because D is injective and no Dᵢ is 0.
2. Apply the hypothesis with k = n+1 to the stationary runner 0. This gives a time t such that every other runner is at distance at least 1/(n+1) from the origin. In other words, ‖t·Dᵢ‖ ≥ 1/(n+1) in ℝ/ℤ for every i. This is the lemma `key`, which uses `dist_eq_norm` and `0 - y = -y`.
3. Colour x ∈ ℝ by c(x) = ⌊(n+1)·frac(t·x)⌋. This value lies in {0,…,n} because frac < 1.
4. Suppose c(x + Dᵢ) = c(x). Then (n+1)·frac(t(x+Dᵢ)) and (n+1)·frac(tx) lie in the same unit interval [m, m+1), so |frac(t(x+Dᵢ)) − frac(tx)| · (n+1) < 1.
5. The difference t·Dᵢ − (frac(t(x+Dᵢ)) − frac(tx)) is an integer. By `AddCircle.norm_eq` and `round_le`, this gives ‖t·Dᵢ‖ ≤ |frac(t(x+Dᵢ)) − frac(tx)|.
6. Combining steps 2, 5 and 4 gives 1 ≤ |…|·(n+1) < 1, which is a contradiction. So c is a proper colouring.

## Why the hypothesis is needed
The colouring is a "rotate, then cut the circle into n+1 equal arcs" construction. It works only if one time t pushes every forbidden distance at least 1/(n+1) away from an integer. That is exactly the guarantee the lonely runner conjecture provides, and it is not known for general n. The integer case alone, χ(G(ℤ, D)) ≤ |D|+1 for every finite D, is open in general. The unconditional bounds are weaker, for example the greedy 2n+1. The argument cannot be run backwards either: a proper (n+1)-colouring need not come from a single dilation t, so the Result does not restate the conjecture.

```lean
/-- Any `n` distinct nonzero forbidden distances on the real line can be avoided by an
`(n+1)`-colouring: no two points at one of the given distances get the same colour. -/
def Result : Prop :=
  ∀ (n : ℕ) (D : Fin n → ℝ), Function.Injective D → (∀ i, D i ≠ 0) →
    ∃ c : ℝ → ℕ, (∀ x, c x < n + 1) ∧ ∀ x : ℝ, ∀ i : Fin n, c (x + D i) ≠ c x
```

## Check report (separate AI call)
Lean proves the result WITHOUT the hypothesis, so it does not come from it
