# Every variety in characteristic p is the image of a smooth variety under a proper surjective map that is an isomorphism over a dense open set

- Hypothesis: #37 Resolution of singularities in characteristic p ([file](../../hypotheses/037-resolution-of-singularities-in-characteristic-p.md), [Lean](../../formal/H037.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [037-every-variety-in-characteristic-p-is-the-image-of-a-smooth-v-try1.lean](037-every-variety-in-characteristic-p-is-the-image-of-a-smooth-v-try1.lean)

## Result
Let k be a perfect field of characteristic p > 0 and let X be a variety over k (integral, separated, of finite type). Then there are a smooth integral k-scheme Y and a proper k-morphism f : Y → X with two properties:
- f is surjective on points, so every point of X, including every singular point, is hit.
- f restricts to an isomorphism over some dense open subset U of X.

## How it follows from the hypothesis
1. Apply the hypothesis to X. This gives a smooth integral Y, a proper k-morphism f : Y → X, and a nonempty open U of X over which f restricts to an isomorphism f⁻¹(U) → U.
2. Density: X is integral, so its underlying space is irreducible. In an irreducible space every nonempty open set is dense, so U is dense.
3. U lies in the image of f: the restriction f⁻¹(U) → U is an isomorphism of schemes, so it is surjective on points. Its value at a point y equals f(y), viewed as a point of U. So every point of U is f of some point of Y.
4. The image is closed: f is proper, hence universally closed, hence a closed map on spaces. So the set-theoretic range of f is closed.
5. Surjectivity: the range is closed and contains U, so it contains the closure of U. By step 2 that closure is all of X, so f is surjective.
6. The converse also holds: a dense open subset of the nonempty space X is nonempty. So Result implies Hypothesis as well (theorem `reverse`).

## Why the hypothesis is needed
Getting a smooth Y with a proper map onto X that is an isomorphism generically is the whole difficulty of resolution of singularities. Steps 2 to 5 only turn a resolution into a surjective one with a dense isomorphism locus. Without the hypothesis no smooth source is available at all. Known substitutes such as alterations are only generically finite, not generically isomorphisms, so they do not give this statement. In dimension 4 and higher this statement is as open as the hypothesis, and step 6 shows the two are equivalent.

```lean
open AlgebraicGeometry CategoryTheory

/-- Every variety over a perfect field of characteristic `p` is the image of a smooth
integral variety under a proper surjective morphism that is an isomorphism over a dense
open subset. -/
def Result : Prop :=
  ∀ (k : Type) [Field k] [PerfectField k] (p : ℕ), p.Prime → CharP k p →
    ∀ (X : Scheme.{0}) (sX : X ⟶ Spec (CommRingCat.of k)),
      IsIntegral X → LocallyOfFiniteType sX → QuasiCompact sX → IsSeparated sX →
      ∃ (Y : Scheme.{0}) (sY : Y ⟶ Spec (CommRingCat.of k)) (f : Y ⟶ X),
        IsIntegral Y ∧ Smooth sY ∧ f ≫ sX = sY ∧ IsProper f ∧
          AlgebraicGeometry.Surjective f ∧
          ∃ U : X.Opens, Dense (U : Set X) ∧ IsIso (morphismRestrict f U)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match:** The English claim and Result say the same thing. Both ask for a smooth integral k-scheme Y and a proper k-morphism f : Y → X that is surjective and an isomorphism over a dense open set, for any variety X over a perfect field of characteristic p.
- **From the wild part:** No, it just restates the hypothesis. The only extra content is surjectivity and density, and both are textbook facts that need no input from the hypothesis:
  - Proper means the image is closed. Birational means the image contains a dense open set. So a proper birational map is surjective.
  - In an irreducible space, every nonempty open set is dense.
  - The submission's own step 6 proves Result ⇔ Hypothesis. Restating the hypothesis in equivalent words adds no mathematics. All the difficulty, existence of resolutions in dimension 4 and up in characteristic p, stays inside the open hypothesis.
- **Novelty:** Known. Calling a resolution surjective is standard folklore; it follows directly from the definition. The search returned one arXiv paper saying the resolution map is not surjective in general. I couldn't check its context, but it is very likely about reducible or non-reduced schemes and does not affect integral X.
- **Searches:** "proper birational morphism of varieties is surjective resolution of singularities"
- **Sources:**
  - [Wikipedia: Resolution of singularities](https://en.wikipedia.org/wiki/Resolution_of_singularities)
  - [Wikipedia: Desingularisation](https://en.wikipedia.com/wiki/Desingularisation)
  - [arXiv 1404.1041, Blowups and Resolution](https://arxiv.org/pdf/1404.1041)
  - [MathWorld: Resolution of Singularities](https://mathworld.wolfram.com/ResolutionofSingularities.html)
- **Verdict:** Don't keep it.
