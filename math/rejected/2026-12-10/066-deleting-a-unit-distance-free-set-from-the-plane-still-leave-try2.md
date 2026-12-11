# Deleting a unit-distance-free set from the plane still leaves a set that needs 6 colors, at every scale

- Hypothesis: #66 The plane needs seven colors ([file](../../hypotheses/066-the-plane-needs-seven-colors.md), [Lean](../../formal/H066.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [066-deleting-a-unit-distance-free-set-from-the-plane-still-leave-try2.lean](066-deleting-a-unit-distance-free-set-from-the-plane-still-leave-try2.lean)

## Result

Fix any distance r > 0. Let A be any set of points in the plane in which no two points are at distance exactly r. Then the rest of the plane still cannot be colored with 5 colors without a repeated distance r: every 5-coloring of the plane has two points outside A, at distance r from each other, with the same color.

In graph terms: take the distance-r graph of the plane and delete any independent set, however large or irregular. The graph that remains still has chromatic number at least 6.

## How it follows from the hypothesis

1. Fix r > 0, a set A with no two of its points at distance r, and a 5-coloring c of the plane. Build a 6-coloring c' as follows: a point p gets the new sixth color if r·p lies in A; otherwise it gets the color c(r·p), seen as one of the first five colors.
2. The hypothesis applied to c' gives points x, y with dist x y = 1 and c' x = c' y.
3. Scaling by r multiplies distances by |r| = r, so dist (r·x) (r·y) = r.
4. There are four cases for whether r·x and r·y lie in A:
   - Both in A: this gives two points of A at distance r, which A forbids.
   - Exactly one in A: one point has the sixth color and the other has one of the first five, so the colors differ and this case cannot happen.
   - Neither in A: then c(r·x) = c(r·y), because the embedding of the five colors into the six is injective. So r·x and r·y are the required points: both outside A, at distance r, with the same color.

Converse: the Result implies the Hypothesis. Suppose some 6-coloring c had no monochromatic unit pair. Take r = 1 and let A be the set of points with the sixth color; A has no two points at distance 1. Recolor the remaining points with the first five colors. The Result then gives two same-colored points outside A at distance 1, which contradicts the assumption on c. So the Result is equivalent to the Hypothesis.

## Why the hypothesis is needed

The Result is equivalent to the Hypothesis (both directions are proved below). Proving it without the Hypothesis would therefore prove that the chromatic number of the plane is at least 7. That is the open Hadwiger–Nelson question.

Even the special case A = ∅, r = 1 says that 5 colors do not suffice. Mathlib has no proof of that, and an elementary argument such as the Moser spindle only gives 4.

```lean
/-- For every distance `r > 0`, every set `A` of points of the plane containing no two
points at distance `r`, and every 5-coloring of the plane, there are two points outside
`A`, at distance `r`, with the same color. That is, removing any independent set from
the distance-`r` graph of the plane leaves a graph of chromatic number at least 6. -/
def Result : Prop :=
  ∀ r : ℝ, 0 < r → ∀ A : Set Plane, (∀ x ∈ A, ∀ y ∈ A, dist x y ≠ r) →
    ∀ c : Plane → Fin 5, ∃ x y : Plane, x ∉ A ∧ y ∉ A ∧ dist x y = r ∧ c x = c y
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: The English text matches the Lean `Result` exactly: for every r > 0, every set A with no two points at distance r, and every 5-coloring, there are two same-colored points outside A at distance r. It also claims equivalence with the hypothesis, and that claim is correct.

The Result is the Hypothesis restated, so FROM_WILD is NO:
- **Scaling:** The parameter r adds nothing, because the plane is similar to itself under scaling.
- **Equivalence:** The step "removing any independent set leaves chromatic number ≥ 6" is the same as "chromatic number ≥ 7". In one direction, a 6-coloring's sixth color class is an independent set, and the other five classes color what remains. In the other direction, an independent set can always be given a new color. This holds for any graph and is standard textbook material.
- **What the proof does:** It is a wrapper that adds one color and rescales. It does not draw any new consequence from the wild assumption. Proving the Result is no harder or easier than proving χ(ℝ²) ≥ 7.

The material is known in the sense that the underlying observation is folklore: χ(G) ≥ k+1 holds exactly when deleting any independent set leaves χ ≥ k. One search found no paper stating it specifically for the plane. That is expected for something too trivial to publish, and the related literature only covers the general graph question.

Verdict: not worth keeping, because it is the hypothesis in different words.

Sources:
- [Cambie–Haslegrave–Kang, "When removing an independent set is optimal for reducing the chromatic number"](https://arxiv.org/abs/2203.13833v2)
- [Moser spindle (Wikipedia)](https://en.wikipedia.org/wiki/Moser_spindle)
- [Chromatic Number of the Plane (cut-the-knot)](https://www.cut-the-knot.org/proofs/ChromaticNumber.shtml)
- [The Fractional Chromatic Number of the Plane](https://arxiv.org/pdf/1501.01647)
