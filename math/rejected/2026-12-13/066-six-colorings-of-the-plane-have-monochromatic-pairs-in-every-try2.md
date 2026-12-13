# Six-colorings of the plane have monochromatic pairs in every disk of a fixed radius, at every scale

- Hypothesis: #66 The plane needs seven colors ([file](../../hypotheses/066-the-plane-needs-seven-colors.md), [Lean](../../formal/H066.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [066-six-colorings-of-the-plane-have-monochromatic-pairs-in-every-try2.lean](066-six-colorings-of-the-plane-have-monochromatic-pairs-in-every-try2.lean)

## Result
There is a constant R > 0 such that for every scale r > 0, every coloring of the plane with six colors, and every center z, the closed disk of radius R·r around z contains two points at distance exactly r that have the same color.

The hypothesis only gives one monochromatic unit pair somewhere in each coloring. The Result is a uniform version. Monochromatic pairs are not just somewhere: they appear in every disk of a fixed size. That size depends on nothing: not on the coloring, the location, or (after rescaling) the distance.

## How it follows from the hypothesis
1. Give the space of all colorings `Plane → Fin 6` the product topology. Because `Fin 6` is finite and discrete, this space is compact (Tychonoff).
2. For a fixed pair of points (a, b), the set of colorings with c a = c b is open. It is the union over the six colors i of the sets {c a = i} ∩ {c b = i}, and each of those is the preimage of an open set under a continuous evaluation map.
3. The hypothesis says these open sets, taken over all unit-distance pairs (a, b), cover the whole space of colorings. By compactness, finitely many of them already cover it. So there is a finite list t of unit-distance pairs such that every 6-coloring makes some pair in t monochromatic.
4. Let R be the sum of the norms of all points in t, plus 1. Every point that appears in t lies within R of the origin.
5. Given r > 0, a coloring c and a center z, apply step 3 to the transformed coloring w ↦ c(z + r·w). This gives a pair (a, b) in t with c(z + r a) = c(z + r b). The points x = z + r a and y = z + r b satisfy dist x y = r · dist a b = r, and dist x z = r‖a‖ ≤ R r. The same bound holds for y.

## Why the hypothesis is needed
Taking r = 1 and z = 0 in the Result gives a monochromatic unit pair in every 6-coloring, which is exactly the hypothesis (see `reverse`). So the Result cannot be proved without the hypothesis, and proving it outright would settle the open part of the Hadwiger–Nelson problem. The forward direction is a real strengthening. It turns "some pair exists" into "pairs exist in every disk of one fixed radius, for all colorings at once", and getting that uniformity needs the compactness argument.

```lean
/-- There is a radius `R` such that, at every scale `r > 0`, every `6`-coloring of the
plane has, inside every closed disk of radius `R * r`, two points at distance exactly `r`
with the same color. -/
def Result : Prop :=
  ∃ R : ℝ, 0 < R ∧ ∀ (r : ℝ), 0 < r → ∀ (c : Plane → Fin 6) (z : Plane),
    ∃ x y : Plane, dist x z ≤ R * r ∧ dist y z ≤ R * r ∧ dist x y = r ∧ c x = c y
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English matches Result exactly: one R > 0 for every r > 0, every coloring c, and every center z; x and y both lie in the closed disk of radius R·r around z; dist x y = r; and c x = c y. It claims nothing extra.
- **Does it rest on the wild part?** The Lean proof uses the hypothesis for real, but Result is the hypothesis restated by a textbook argument. Steps 1–3 are the de Bruijn–Erdős compactness theorem applied to the unit-distance graph. They give a finite unit-distance graph G that cannot be 6-colored, which is exactly the "If true" consequence already listed with the hypothesis. Steps 4–5 only use the symmetries of the plane: R is a bound on how far G's vertices are from the origin, and moving and scaling G gives a copy of it in every disk of radius R·r. Any finite G has bounded size, so after compactness nothing new is shown. The `reverse` direction makes Result logically equivalent to the hypothesis. So Result is a known restatement of "some finite unit-distance graph has chromatic number ≥ 7" plus translation and scaling. That is a disguised equivalent, which the criteria count as NO.
- **Novelty.** It's folklore. Under the axiom of choice, χ(plane) equals the largest chromatic number of a finite unit-distance graph (de Bruijn–Erdős 1951). Every finite witness, such as the 5-chromatic graphs of de Grey and others, has bounded diameter and can be placed in any disk at any scale. Searched "de Bruijn Erdős chromatic number of the plane finite unit distance graph compactness bounded diameter". None of the sources states the "every disk of radius R·r" wording outright, but it follows from what they do state with no extra idea.
- **Verdict.** Not worth keeping. It is the known compactness reformulation of the open hypothesis, not a new consequence of it.

Sources:
- [De Bruijn–Erdős theorem (graph theory)](https://www.wikiwand.com/en/articles/De_Bruijn–Erdős_theorem_(graph_theory))
- [MathWorld: de Bruijn–Erdős compactness theorem](https://mathworld.wolfram.com/deBruijn-ErdosCompactnessTheorem.html)
- [Chromatic number of the plane (Tao's optimization-problems constants, 27a)](https://teorth.github.io/optimizationproblems/constants/27a.html)
- [Coloring distance graphs on the plane (arXiv 2201.04499)](https://arxiv.org/pdf/2201.04499)
- [A Finite Graph Approach to the Probabilistic Hadwiger–Nelson Problem (arXiv 2008.07987)](https://arxiv.org/pdf/2008.07987)
- [Hadwiger–Nelson problem (Wikipedia)](https://en.wikipedia.org/wiki/Hadwiger%E2%80%93Nelson_problem)
