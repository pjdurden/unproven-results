# Under the hypothesis, every 6-coloring of the plane has one color class that realizes infinitely many integer distances

- Hypothesis: #66 The plane needs seven colors ([file](../../hypotheses/066-the-plane-needs-seven-colors.md), [Lean](../../formal/H066.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [066-under-the-hypothesis-every-6-coloring-of-the-plane-has-one-c-try1.lean](066-under-the-hypothesis-every-6-coloring-of-the-plane-has-one-c-try1.lean)

## Result

For every coloring of the Euclidean plane with six colors, there is a single color i that realizes infinitely many positive integer distances. That is, there are infinitely many positive integers n such that the color class of i contains two points exactly n apart.

## How it follows from the hypothesis

1. **Scaling.** Fix a 6-coloring c and a natural number n. Let a = n + 1 and define the coloring c'(z) = c(a·z). Apply the hypothesis to c'. This gives points x, y with dist x y = 1 and c(a·x) = c(a·y).
2. **Distance n + 1.** Since dist(a·x, a·y) = |a|·dist(x, y) = n + 1, the points a·x and a·y have the same color and are exactly n + 1 apart. Call that color f(n).
3. **Choice.** Doing this for every n gives a function f : ℕ → Fin 6. The color f(n) realizes the distance n + 1.
4. **Pigeonhole.** ℕ is infinite and Fin 6 is finite, so some fiber f⁻¹{i} is infinite.
5. **Conclusion.** The map k ↦ k + 1 is injective on that fiber. Its image lies in the set of positive integers n for which color i contains two points exactly n apart. So that set is infinite.

## Why the hypothesis is needed

Without the hypothesis, nothing rules out a 6-coloring in which every color class avoids all integer distances from some point on. In that case, each color would realize only finitely many integer distances. No argument is known that excludes such a coloring.

The general facts that hold for any finite coloring are much weaker. For example, some color class is uncountable, so it realizes arbitrarily small distances and uncountably many distances overall. None of this forces any particular distance to appear, and certainly not infinitely many integer ones.

The proof needs one fresh monochromatic unit pair for each rescaled copy of the coloring, which means using the hypothesis once for every integer. The pigeonhole step then collects these pairs into a single color class.

```lean
/-- In every 6-coloring of the plane, some single color class contains pairs of
points at infinitely many distinct positive integer distances. -/
def Result : Prop :=
  ∀ c : Plane → Fin 6, ∃ i : Fin 6,
    Set.Infinite {n : ℕ | 0 < n ∧ ∃ x y : Plane, dist x y = (n : ℝ) ∧ c x = i ∧ c y = i}
```

## Check report (separate AI call)
Lean proves the result WITHOUT the hypothesis, so it does not come from it
