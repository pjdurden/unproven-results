# Integer combinations of two distinct zeta zero heights are dense in the reals

- Hypothesis: #5 Linear independence of zeta zeros ([file](../../hypotheses/005-linear-independence-of-zeta-zeros.md), [Lean](../../formal/H005.lean))
- Date: 2026-12-16
- Status: REJECTED
- Lean: [005-integer-combinations-of-two-distinct-zeta-zero-heights-are-d-try1.lean](005-integer-combinations-of-two-distinct-zeta-zero-heights-are-d-try1.lean)

## Result

For any two distinct positive ordinates `γ₁ ≠ γ₂` of nontrivial zeros of the Riemann zeta function, the set of integer combinations
`{m·γ₁ + n·γ₂ : m, n ∈ ℤ}`
is dense in `ℝ`. In other words, every real number can be approximated to arbitrary precision by integer combinations of the heights of any two distinct zeros.

## How it follows from the hypothesis

1. Fix positive ordinates `γ₁ ≠ γ₂`. They determine two distinct elements `a ≠ b` of the index type `zetaZeroOrdinates` whose values are `γ₁` and `γ₂`.
2. Apply `linearIndependent_iff'` to the hypothesis with the two element Finset `{a, b}` and the rational coefficients `m` at `a` and `n` at `b`. Any integer relation `m·γ₁ + n·γ₂ = 0` then forces `m = 0` and `n = 0`.
3. The set `G = {m·γ₁ + n·γ₂}` is an additive subgroup of `ℝ`, and it contains the positive number `γ₂`.
4. Dichotomy, proved directly: either `G` has positive elements below every `ε > 0`, or all elements of `G` are integer multiples of one real `s`. In the second case `s` is the infimum of the positive elements of `G`. It is positive. It lies in `G`, since otherwise two elements of `G` slightly above `s` would differ by a positive element smaller than `s`. Subtracting `⌊x/s⌋·s` from any `x ∈ G` leaves an element of `G` in `[0, s)`, which must be `0`.
5. If `G` has arbitrarily small positive elements, it is dense: given `x` and `r > 0`, choose `g ∈ G` with `0 < g < r`. Then `⌊x/g⌋·g` lies in `G` within `r` of `x`.
6. In the other case `γ₁ = k·s` and `γ₂ = l·s` with `k, l` integers. Then `l·γ₁ + (−k)·γ₂ = 0`, so step 2 gives `l = 0`, whence `γ₂ = 0`. This contradicts `γ₂ > 0`, so `G` is dense.

## Why the hypothesis is needed

The discrete alternative in step 4 is exactly what happens for commensurable heights. If two distinct zeros had ordinates with rational ratio, say `γ₂ = (p/q)·γ₁`, then every integer combination would lie in the discrete group `(γ₁/q)·ℤ`, and the Result would be false for that pair. The known symmetries of zeta relate `ρ` to `1−ρ` and to its complex conjugate, and they say nothing about ratios of distinct positive ordinates. Zero free regions and zero counting estimates do not exclude a rational ratio either. The proof excludes it using only the absence of rational linear relations among the ordinates, which is the hypothesis. Steps 3 to 6 convert that arithmetic statement into a topological one about the whole real line.

```lean
/-- The additive subgroup of `ℝ` consisting of all integer combinations of two reals. -/
def pairGroup (a b : ℝ) : AddSubgroup ℝ where
  carrier := {x : ℝ | ∃ m n : ℤ, x = (m : ℝ) * a + (n : ℝ) * b}
  zero_mem' := ⟨0, 0, by push_cast; ring⟩
  add_mem' := by
    rintro x y ⟨m₁, n₁, rfl⟩ ⟨m₂, n₂, rfl⟩
    exact ⟨m₁ + m₂, n₁ + n₂, by push_cast; ring⟩
  neg_mem' := by
    rintro x ⟨m, n, rfl⟩
    exact ⟨-m, -n, by push_cast; ring⟩

/-- For any two distinct positive ordinates of nontrivial zeros of the Riemann zeta
function, the integer combinations of the two ordinates form a dense subset of `ℝ`. -/
def Result : Prop :=
  ∀ γ₁ ∈ zetaZeroOrdinates, ∀ γ₂ ∈ zetaZeroOrdinates, γ₁ ≠ γ₂ →
    Dense {x : ℝ | ∃ m n : ℤ, x = (m : ℝ) * γ₁ + (n : ℝ) * γ₂}
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:

**Verdict: not worth keeping.** The statement is correct and honestly conditional, but it is a two-element special case of the hypothesis in topological language.

**MATCH**
- The English quantifies over any two distinct positive ordinates of nontrivial zeros and asserts that {mγ₁ + nγ₂ : m, n ∈ ℤ} is dense in ℝ. `Result` says exactly that.
- The "in other words" sentence only unpacks density.
- `pairGroup` does not appear in `Result`, which is harmless.
- Ordinates are counted as a set, so multiple zeros, or different zeros at the same height, count as one ordinate. The phrase "heights of any two distinct zeros" is therefore slightly loose, but the main claim says "distinct positive ordinates".

**FROM_WILD**
- For nonzero reals a and b, ℤa + ℤb is dense in ℝ if and only if a/b is irrational. This is a textbook fact, and my search indicates it is already in Mathlib.
- So `Result` is equivalent to "γ₁/γ₂ is irrational for all distinct positive ordinates". That is the same as ℚ-linear independence of every two-element subset of the ordinates.
- The hypothesis is used only once, instantiated at the Finset {a, b}. Steps 3 to 6 reprove the standard dichotomy that a subgroup of ℝ is either dense or cyclic, and they use nothing about zeta beyond γ > 0.
- The same proof works for any linearly independent family of reals, so zeta is decorative.
- In the result's favour, it is not vacuous, and I know of no unconditional proof. Pairwise irrationality of the ratios appears to be open. The "Why the hypothesis is needed" section is right about that.
- Even so, needing an open input does not rescue it. Under your criteria, a restatement or special case is a NO. It also uses none of the strength of full independence, meaning relations among three or more ordinates, which is what drives results such as Ingham's.

**NOVELTY**
- I ran three web searches: irrational ratios of zeta ordinates, density of integer combinations of two ordinates, and the general two-generator density criterion. I read only the search summaries, not the full papers.
- I did not find this exact sentence about zeta ordinates. "NOT FOUND" reflects that literal wording only. Both ingredients are known, and the combination is a one-line corollary that a specialist would not record as a result.
- Nearest items:
  - Density criterion (dense if and only if a/b is irrational), Mathlib documentation: https://bjoernkjoshanssen.github.io/jxm/docs/Mathlib/Topology/Instances/AddCircle/DenseSubgroup.html
  - Comparative Prime Number Theory Problem List: https://arxiv.org/pdf/2407.03530. As summarised, it asks for a proof that the positive ordinates are not all rational multiples of one another. `Result` would imply this, which supports the view that the pairwise statement is open.
  - Linear relations of zeroes of the zeta-function (the hypothesis source): https://ar5iv.labs.arxiv.org/html/1209.3843
  - Wolf, on the conjectured irrationality of the zeros: https://arxiv.org/pdf/1002.4171
