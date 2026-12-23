# Under the hypothesis, in every six-coloring of the plane one color class has distances dense in an interval

- Hypothesis: #66 The plane needs seven colors ([file](../../hypotheses/066-the-plane-needs-seven-colors.md), [Lean](../../formal/H066.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [066-under-the-hypothesis-in-every-six-coloring-of-the-plane-one-try2.lean](066-under-the-hypothesis-in-every-six-coloring-of-the-plane-one-try2.lean)

## Result
Assume every 6-coloring of the Euclidean plane has two points at distance exactly 1 with the same color. Then for every 6-coloring of the plane there is a color i and an interval (a, b) with 0 < a < b such that the distances realized inside color class i are dense in (a, b). In other words, every number in (a, b) is a limit of distances between pairs of points that both have color i.

## How it follows from the hypothesis
1. **Scaling.** Fix a coloring c and a distance r > 0. Apply the hypothesis to the coloring z ↦ c(r·z). This gives points x, y with dist x y = 1 and c(r·x) = c(r·y). So r·x and r·y have the same color under c and are at distance |r|·1 = r. Every positive real is therefore realized as a distance inside at least one of the six color classes. Write D_i for the set of distances realized inside class i.
2. **A closed cover of ℝ.** The seven closed sets (-∞, 0], closure(D_0), ..., closure(D_5) cover all of ℝ by step 1.
3. **Baire category.** ℝ is a Baire space and the cover is countable, so the union of the interiors of these sets is dense in ℝ. In particular it meets the open set (0, ∞). This gives a point p > 0 in the interior of one of the seven sets.
4. **Ruling out the extra set.** p cannot be in the interior of (-∞, 0], because p > 0. So p is in the interior of closure(D_i) for some color i.
5. **Producing the interval.** There is an ε > 0 such that the ball of radius ε around p lies inside closure(D_i). Set δ = min(ε, p). Then a = p - δ/2 and b = p + δ/2 satisfy 0 < a < b, and (a, b) ⊆ closure(D_i).

## Why the hypothesis is needed
Without the hypothesis, nothing forces the six distance sets D_i to cover even one distance. In an arbitrary 6-coloring the color classes may be non-measurable sets built using choice. Steinhaus-type arguments need a class that is measurable with positive measure, and nothing guarantees one here. Counting arguments show that some class has an uncountable distance set, but an uncountable set can still be nowhere dense. The hypothesis supplies what is missing: after rescaling, the six distance sets together cover all of (0, ∞). Baire category then turns that cover into density on an interval for a single class.

```lean
/-- The set of distances realized by two points that both have color `i`. -/
def distSet (c : Plane → Fin 6) (i : Fin 6) : Set ℝ :=
  {r | ∃ x y : Plane, c x = i ∧ c y = i ∧ dist x y = r}

/-- In every six-coloring of the plane, some single color class realizes a set
of distances that is dense in some interval of positive reals. -/
def Result : Prop :=
  ∀ c : Plane → Fin 6, ∃ i : Fin 6, ∃ a b : ℝ,
    0 < a ∧ a < b ∧ Set.Ioo a b ⊆ closure (distSet c i)
```

## Check report (separate AI call)
Lean proves the result WITHOUT the hypothesis, so it does not come from it
