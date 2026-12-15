# Mapping the plane into a disc with a hole always squeezes some pair at every prescribed distance, at every place and scale, by a uniform amount

- Hypothesis: #66 The plane needs seven colors ([file](../../hypotheses/066-the-plane-needs-seven-colors.md), [Lean](../../formal/H066.lean))
- Date: 2026-12-15
- Status: REJECTED
- Lean: [066-mapping-the-plane-into-a-disc-with-a-hole-always-squeezes-so-try2.lean](066-mapping-the-plane-into-a-disc-with-a-hole-always-squeezes-so-try2.lean)

## Result
Let D be the closed unit disc with a hole of radius δ > 0 removed around its centre (the hole may be as small as you like). There are constants ρ < 1 and L > 0, depending only on δ, such that the following holds for **every** map f from the plane to D, with no continuity or measurability assumed. For every point p and every distance d > 0, there are two points x, y within L·d of p, at distance exactly d, whose images satisfy |f(x) − f(y)| ≤ ρ.

So no map into a punctured disc of radius 1 can keep all pairs at distance d at least 1 apart, or even nearly 1 apart. The failure appears in every disc of radius L·d, with the same loss 1 − ρ for all maps, places and scales.

The hole matters. The classical seven-coloring of the plane by hexagons gives a map from the plane to the centre and the six vertices of a regular hexagon of side 1. This map lands in the full unit disc and keeps all pairs at distance 1 at least 1 apart. (This remark is background and is not part of the Lean statement.)

## How it follows from the hypothesis
1. **Cone estimate** (`cone_aux`, `cone`). In coordinates along two unit vectors at 60 degrees, the squared length is a² + ab + b². If two points have a > 0, b ≥ 0 and length at most 1, their distance is strictly less than 1.
2. **Six sectors** (`sec_exists`, `sec_close`, `close_of_sec`). Six half-open 60 degree sectors cover the plane without the origin. By step 1 and rotation, two points of the punctured unit disc in the same sector are less than 1 apart.
3. **Use of the hypothesis** (`no_map`). Let φ be any map from the plane to the punctured unit disc. Color x by the sector containing φ(x). This uses six colors, so some x, y at distance 1 share a sector, and |φ(x) − φ(y)| < 1.
4. **Assume no uniform constants exist** (`hbad` in `main`). Then for each n there are a map fₙ, a centre pₙ and a scale dₙ such that all pairs at distance dₙ inside the disc of radius (n+1)dₙ around pₙ have images more than 1 − 1/(n+1) apart.
5. **Recentre and rescale** (`move_near`, `move_dist`). Put gₙ(x) = fₙ(pₙ + dₙx). The bad discs now have centre 0 and radius n+1, and the relevant distance is 1.
6. **Pass to a limit** (`hlim`). The closed unit disc is compact, so gₙ(x) converges along a fixed ultrafilter for every x at once. Call the limit φ(x). The bounds δ ≤ |φ(x)| ≤ 1 survive, and this is where the hole is needed.
7. **Contradiction.** Any fixed pair x, y at distance 1 eventually lies in the disc of radius n+1, so |φ(x) − φ(y)| ≥ 1 for every such pair. This contradicts step 3.

## Why the hypothesis is needed
Step 3 uses all six colors, one for each sector. The result cannot hold without the hypothesis, and `reverse` proves this in Lean. Given a six-coloring with no two points at distance 1 of the same color, send each color to its own vertex of a regular hexagon inscribed in the unit circle. Distinct vertices are at least 1 apart, so every pair at distance 1 has images at least 1 apart, which contradicts the result already for δ = 1. An unconditional proof would therefore show that the plane needs seven colors, which is open.

The hypothesis concerns one exact distance and gives one pair somewhere. The result concerns arbitrary maps into a continuous region, and it gives a fixed loss and a fixed search radius at every place and scale. These come from the sector geometry, the similarities of the plane and the compactness argument.

```lean
/-- For every hole size `δ > 0` there are constants `ρ < 1` and `L > 0` such that every map `f`
from the plane to the closed unit disc with the hole `‖z‖ < δ` removed has, near every point `p`
and for every distance `d > 0`, two points at distance exactly `d`, both within `L * d` of `p`,
whose images are at most `ρ` apart. No regularity of `f` is assumed. -/
def Result : Prop :=
  ∀ δ : ℝ, 0 < δ →
    ∃ ρ : ℝ, ρ < 1 ∧ ∃ L : ℝ, 0 < L ∧
      ∀ f : Plane → Plane, (∀ x : Plane, δ ≤ ‖f x‖ ∧ ‖f x‖ ≤ 1) →
        ∀ p : Plane, ∀ d : ℝ, 0 < d →
          ∃ x y : Plane, dist x p ≤ L * d ∧ dist y p ≤ L * d ∧ dist x y = d ∧
            dist (f x) (f y) ≤ ρ
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND

NOTES:

**MATCH.** The quantifier order in Lean is δ, then ρ and L, then f, p and d. This gives constants that depend only on δ, as the English says.
- Exact distance d, location within L·d of p, the image bound ≤ ρ, and no regularity assumption on f all agree with Lean.
- For δ > 1 the statement is vacuous, which is harmless.
- The seven-point hexagon remark is correct and is flagged as outside the Lean statement.
- The converse (`reverse`) is not part of `Result`. I took it as described. It is easy to see by hand: send the six colors to the hexagon vertices, with δ = 1.

**FROM_WILD.** This was the close call. The case for YES is real:
- `Result` is not provable from known mathematics, because it implies the hypothesis.
- All six colors are used.
- The known unconditional seven-color theorem needs an interval of forbidden distances, not one exact distance, so it does not give `Result` (https://arxiv.org/pdf/2304.10163).

I still answer NO, because `Result` is the hypothesis restated in different language:
1. Let H be the graph on the punctured disc that joins points at distance ≥ 1. The six sectors give a homomorphism H → K6, and the inscribed hexagon gives K6 → H. So H and K6 are homomorphically equivalent.
2. For any graph G, "G has no map to H" is therefore the same statement as "G is not 6-colorable". With G the unit distance graph of the plane, the core of `Result` is exactly the hypothesis. The hypothesis enters once, by composing with the sector coloring.
3. The "arbitrary maps into a continuous region" feature adds only the elementary fact that a 60° half-open sector of the punctured unit disc has no two points at distance ≥ 1.
4. The uniform ρ and L come from routine compactness. By de Bruijn–Erdős there is a finite non-6-colorable unit distance graph, which fixes L. Compactness of the maps from its finite vertex set into the closed annulus fixes ρ < 1. "Every place and scale" is just moving that finite graph by similarities.
5. The argument is not specific to the plane or to seven colors. It works for any non-6-colorable graph, with the similarities added for geometry. No new consequence of the plane needing seven colors appears.

The proved equivalence shows that the hypothesis is necessary, but it also supports the restatement objection. If your standard counts a nontrivial-looking equivalent as a keeper, this is a clean one. Under the rule "restatement, or unsure, means NO", it fails.

**NOVELTY.** I ran four searches:
- maps from the plane to a disc or punctured disc, with sectors
- circular and vector colorings of the plane
- bounded maps that keep unit-distance pairs at least 1 apart
- homomorphisms to Borsuk or annulus graphs

None returned this statement. This was a search of results and summaries, not a full literature review. The nearest items were:
- Circular coloring of the plane, the closest in spirit, since it maps points to a circle with unit-distance pairs kept apart: DeVos et al., "Circular colouring the plane" (https://epubs.siam.org/doi/10.1137/060664276), and the upper bound (https://arxiv.org/pdf/1506.01886).
- Background, including the de Bruijn–Erdős reduction: https://en.wikipedia.org/wiki/Hadwiger%E2%80%93Nelson_problem
- Lower bound of 5: https://arxiv.org/pdf/1804.02385

NOT FOUND means only that the exact formulation did not turn up. The ingredients (homomorphic equivalence, de Bruijn–Erdős and compactness) are standard, and an expert would likely treat it as an exercise.
