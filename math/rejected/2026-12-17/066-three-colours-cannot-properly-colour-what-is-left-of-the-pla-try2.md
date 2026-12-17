# Three colours cannot properly colour what is left of the plane after removing three sparse families of disks

- Hypothesis: #66 The plane needs seven colors ([file](../../hypotheses/066-the-plane-needs-seven-colors.md), [Lean](../../formal/H066.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [066-three-colours-cannot-properly-colour-what-is-left-of-the-pla-try2.lean](066-three-colours-cannot-properly-colour-what-is-left-of-the-pla-try2.lean)

## Result
Let S₀, S₁, S₂ be any three sets of points in the plane, each with any two distinct points at distance at least 2. Around every point of every Sᵢ, remove the open disk of radius 1/2. Call what is left A: the points at distance at least 1/2 from all three sets. Then every 3-colouring of the plane gives the same colour to two points of A that are exactly distance 1 apart. Only the colours on A matter.

Concrete case: take the three cosets 2ℤ², 2ℤ² + (1,0) and 2ℤ² + (0,1). Each one is 2-separated. Together they contain every integer point except those with both coordinates odd. The removed disks cover 3π/16 ≈ 59% of the plane. What is left, A, is a set of small curved pieces, and some of them touch only at single tangency points. Even so, A has no 3-colouring without a same-coloured pair at distance 1.

## How it follows from the hypothesis
1. Fix S₀, S₁, S₂ and a colouring c : Plane → Fin 3. Define `recolor S c : Plane → Fin 6` as follows. If x is within 1/2 of some point of some Sᵢ, give x colour i, choosing one such i. Otherwise give x colour c(x) + 3.
2. Apply the Hypothesis to `recolor S c`. This gives points x and y with dist x y = 1 and the same new colour.
3. Suppose both points lie in removed disks with the same index i, near p ∈ Sᵢ and q ∈ Sᵢ.
   - If p = q, the triangle inequality gives dist x y < 1/2 + 1/2 = 1, which is a contradiction.
   - If p ≠ q, then 2 ≤ dist p q ≤ dist x p + dist x y + dist y q < 1/2 + 1 + 1/2 = 2, which is also a contradiction.
4. Suppose exactly one of the two points lies in a removed disk. Then one colour value is below 3 and the other is at least 3, so the colours differ. This is a contradiction.
5. So neither point lies in a removed disk. Then c x = c y, and both points are at distance at least 1/2 from every Sᵢ.

## Why the hypothesis is needed
The argument also runs in reverse. Suppose A had a 3-colouring with no same-coloured pair at distance 1 inside A. Colour each removed disk around a point of Sᵢ with a new colour i. Two points in the same disk are less than 1 apart. Two points in different disks of the same family are more than 2 − 1 = 1 apart. So this would give a 6-colouring of the whole plane with no same-coloured pair at distance 1, and the Hypothesis would be false. Ruling out every such colouring of A is therefore exactly as hard as part of the Hadwiger–Nelson question at six colours.

With all Sᵢ empty, the Result says the plane cannot be 3-coloured, which is known. The general statement does not follow from that case. The removed disks can be placed to destroy any fixed finite configuration, so the standard small certificates showing that 3 colours fail can be broken up.

```lean
/-- Distinct points of `S` are at distance at least `2`. -/
def TwoSeparated (S : Set Plane) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, p ≠ q → 2 ≤ dist p q

/-- Remove open disks of radius `1/2` around three `2`-separated point sets.
Every 3-colouring of the plane has a monochromatic unit-distance pair whose
two points both lie outside all the removed disks. -/
def Result : Prop :=
  ∀ S : Fin 3 → Set Plane, (∀ i, TwoSeparated (S i)) →
    ∀ c : Plane → Fin 3, ∃ x y : Plane, dist x y = 1 ∧ c x = c y ∧
      (∀ i, ∀ p ∈ S i, (1:ℝ)/2 ≤ dist x p) ∧
      (∀ i, ∀ p ∈ S i, (1:ℝ)/2 ≤ dist y p)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **Match.** The English statement says what `Result` says and nothing more: any three 2-separated sets, open disks of radius 1/2 removed around their points, and every 3-colouring has a same-coloured unit-distance pair with both points at distance ≥ 1/2 from every point of every Sᵢ. "Only the colours on A matter" adds no claim. The concrete example checks out: each coset of 2ℤ² removes area π/16 per unit area, and disks from different cosets are tangent, not overlapping, so 3π/16 ≈ 59% is right. The "Why the hypothesis is needed" section is commentary and is not part of what Lean checked.
- **From the wild part: no.** The submission's own reverse argument shows that `Result` is the Hypothesis restricted to a special family of 6-colourings: those where colours 0, 1 and 2 are exactly unions of radius-1/2 disks around 2-separated centres, and only colours 3–5 are free. The proof just defines one 6-colouring (`recolor`) and applies the Hypothesis to it. That is a direct instantiation of the Hypothesis, which the rubric says counts as NO. The claim that ruling these colourings out is "exactly as hard as part of Hadwiger–Nelson at six colours" is not a reason to keep it. It means the result is a restricted version of the same open problem, not a new consequence of it.
- **Another caution.** It is plausible, though not proved, that `Result` could be settled directly. For example, one might show that A always contains a 4-chromatic unit-distance graph, which would make the Hypothesis unnecessary. Either way, the Hypothesis is used only by plugging in one colouring.
- **Novelty.** One search: "chromatic number plane six colors three color classes unions of disks radius 1/2 Hadwiger-Nelson special colorings". The closest known results restrict all colour classes. Colourings whose regions are bounded by Jordan curves need at least 6 colours, and colourings by arbitrary polygonal regions need 7. Pritikin and Parts showed that 99.985% of the plane can be properly 6-coloured. Nothing I found states this mixed setting, with three colour classes fixed as disk unions and three left arbitrary.
- **Sources:**
  - [Hadwiger–Nelson problem (Wikipedia)](https://en.wikipedia.com/wiki/Hadwiger-Nelson_problem)
  - [On the chromatic number of the plane for map-type colorings (arXiv 2502.01958)](https://arxiv.org/html/2502.01958v1)
  - [Neural Discovery in Mathematics (arXiv 2501.18527)](https://arxiv.org/pdf/2501.18527)
  - [6-colourings of subsets of the plane](https://tagteam.harvard.edu/hub_feeds/3916/feed_items/2493631)
  - [The chromatic number of the plane is at least 5](https://ar5iv.labs.arxiv.org/html/1804.02385)
  - [Chromatic number of Euclidean plane (arXiv 1507.00025)](https://arxiv.org/pdf/1507.00025)
