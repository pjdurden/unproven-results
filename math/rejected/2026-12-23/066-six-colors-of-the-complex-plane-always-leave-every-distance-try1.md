# Six colors of the complex plane always leave every distance monochromatic

- Hypothesis: #66 The plane needs seven colors ([file](../../hypotheses/066-the-plane-needs-seven-colors.md), [Lean](../../formal/H066.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [066-six-colors-of-the-complex-plane-always-leave-every-distance-try1.lean](066-six-colors-of-the-complex-plane-always-leave-every-distance-try1.lean)

## Result
Take any coloring of the complex plane ℂ with six colors and any positive real number r. Then some two complex numbers z and w with |z − w| = r have the same color. So no 6-coloring of ℂ can avoid any given distance, not just distance 1.

## How it follows from the hypothesis
1. Fix r > 0 and a coloring c : ℂ → Fin 6. Let e : ℂ ≃ ℝ² be the linear isometry that sends a complex number to its coordinates in the orthonormal basis {1, i} (`Complex.orthonormalBasisOneI.repr`).
2. Define a 6-coloring of the Euclidean plane by c'(p) = c(r · e⁻¹(p)). This pulls c back through the isometry and then scales by r.
3. Apply the hypothesis to c'. It gives points x, y in the plane with dist x y = 1 and c'(x) = c'(y).
4. Set z = r · e⁻¹(x) and w = r · e⁻¹(y). By the definition of c', they have the same color under c.
5. Their distance is dist(r·a, r·b) = ‖r‖ · dist(a, b) = r · dist(e⁻¹x, e⁻¹y) = r · dist(x, y) = r. This uses homogeneity of the norm, the fact that e⁻¹ is an isometry, and r > 0.

## Why the hypothesis is needed
The result implies the hypothesis back again: take r = 1 and push a coloring of ℝ² onto ℂ through the same isometry (theorem `reverse`). So the result is equivalent to the open Hadwiger–Nelson bound χ(ℝ²) ≥ 7. Proving it without the hypothesis would settle that open problem. Without it, the hexagon-tiling 7-coloring shows only that seven colors suffice, and nothing known stops some 6-coloring from avoiding a particular distance.

```lean
/-- For every positive distance r, every coloring of the complex plane with six
colors has two points at distance exactly r with the same color. -/
def Result : Prop :=
  ∀ r : ℝ, 0 < r → ∀ c : ℂ → Fin 6, ∃ z w : ℂ, dist z w = r ∧ c z = c w
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: This should not be kept. The Result is the Hypothesis restated. It moves from ℝ² to ℂ through the standard isometry {1, i} and rescales distance 1 to distance r. The proof even notes the equivalence itself (theorem `reverse`: take r = 1). The hypothesis is used once, on a coloring pulled back through an isometry and a scaling. Nothing about the plane needing seven colors enters beyond that one use.

**Match:** The body of the English claim says what Result says: for every r > 0 and every 6-coloring of ℂ, some pair of points at distance r gets the same color. The headline "every distance monochromatic" is loose, but it is accurate, because swapping the order of the quantifiers over r and c gives an equivalent statement.

**Novelty:** It is standard that the chromatic number of the plane is scale invariant. A coloring that avoids distance 1 becomes one that avoids distance r after scaling by r, and ℂ is isometric to ℝ². Textbook treatments state the problem for "a fixed distance" for exactly this reason. My one search didn't turn up a source stating scale invariance outright. The statement is still folklore, and the proof is a single scaling step.

Searched: "Hadwiger-Nelson chromatic number of the plane scale invariant any distance r equivalent unit distance".

Sources:
- [Hadwiger–Nelson problem (Wikipedia)](https://en.wikipedia.org/wiki/Hadwiger%E2%80%93Nelson_problem)
- [MathWorld: Hadwiger-Nelson Problem](https://mathworld.wolfram.com/Hadwiger-NelsonProblem.html)
- [de Grey, The chromatic number of the plane is at least 5](https://arxiv.org/pdf/1804.02385)
- [Coloring distance graphs on the plane](https://arxiv.org/pdf/2201.04499)
