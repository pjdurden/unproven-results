# Every proper variety in characteristic p has a smooth proper model mapping onto it birationally

- Hypothesis: #37 Resolution of singularities in characteristic p ([file](../../hypotheses/037-resolution-of-singularities-in-characteristic-p.md), [Lean](../../formal/H037.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [037-every-proper-variety-in-characteristic-p-has-a-smooth-proper-try2.lean](037-every-proper-variety-in-characteristic-p-has-a-smooth-proper-try2.lean)

## Result
Let k be a perfect field of characteristic p > 0, and let X be a proper variety over k. Here that means an integral k-scheme whose structure map is of finite type, separated and universally closed. Then there is a smooth, proper, integral k-scheme Y with a k-morphism f : Y → X such that:
- f is surjective on points, and
- f is an isomorphism over some nonempty open subset of X.

So every proper variety in characteristic p has a smooth complete birational model that dominates it and covers all of its points. For function fields of transcendence degree at least 4 in characteristic p, the existence of a smooth complete model is an open problem.

## How it follows from the hypothesis
1. Apply the Hypothesis to X. This gives a smooth integral Y, a k-morphism f : Y → X with f followed by sX equal to sY, f proper, and an open U ⊆ X with U nonempty and f restricted over U an isomorphism.
2. The structure map sX is of finite type, separated and universally closed, so it is proper. A composite of proper morphisms is proper, so sY = f ≫ sX is proper. This makes Y a smooth proper k-variety.
3. The restriction of f over U is an isomorphism, so it is surjective onto U. Following a point back through the inclusion of f⁻¹(U) into Y shows that U lies in the image of f.
4. X is integral, so it is irreducible. A nonempty open subset of an irreducible space is dense, so U is dense.
5. f is proper, so it is universally closed, so it is a closed map. Its image is therefore closed. A closed set that contains a dense set is everything, so f is surjective.

## Why the hypothesis is needed
Known results do not give this:
- Generic smoothness gives a smooth dense open of X, but that open is not proper.
- De Jong's alterations give a smooth proper Y over X, but the map Y → X is only generically finite, not birational.

Making a smooth proper model birational to an arbitrary proper variety in characteristic p, in dimension 4 or more, is exactly the open part of resolution. The proof uses the properness of f twice, both essentially:
- to make Y proper over k (step 2);
- to force f to be surjective (step 5).

This is the part of the hypothesis that the rejected generic-smoothness result never used.

```lean
open AlgebraicGeometry CategoryTheory

/-- Every proper variety over a perfect field of characteristic `p > 0` is the
surjective image of a smooth proper integral `k`-scheme under a `k`-morphism
that is an isomorphism over a nonempty open subset. -/
def Result : Prop :=
  ∀ (k : Type) [Field k] [PerfectField k] (p : ℕ), p.Prime → CharP k p →
    ∀ (X : Scheme.{0}) (sX : X ⟶ Spec (CommRingCat.of k)),
      IsIntegral X → LocallyOfFiniteType sX → QuasiCompact sX → IsSeparated sX →
      UniversallyClosed sX →
      ∃ (Y : Scheme.{0}) (sY : Y ⟶ Spec (CommRingCat.of k)) (f : Y ⟶ X),
        IsIntegral Y ∧ Smooth sY ∧ IsProper sY ∧ f ≫ sX = sY ∧
          Surjective f ∧ IsBirationalMorphism f
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English describes Result accurately. The Lean `LocallyOfFiniteType` plus `QuasiCompact` means finite type, and with `IsSeparated` and `UniversallyClosed` that makes X proper over k. The conclusion is exactly what the English says: Y is integral, smooth and proper over k, f is a k-morphism, f is surjective, and f is an isomorphism over a nonempty open set. The English adds nothing beyond Result apart from commentary.
- **FROM_WILD: NO, because Result is just the hypothesis again.** Result is the hypothesis applied only to proper X. The two extra conclusions are routine: properness of sY comes from composing proper maps, and surjectivity comes from a closed image containing a dense open set. The reverse direction also holds by standard tools. Given a non-proper X, take a Nagata compactification X̄, apply Result to X̄, and pull back over X. The restriction f⁻¹(X) → X is proper and birational, and f⁻¹(X) is open in a smooth integral Y, so it is smooth and integral. So Result is equivalent to the hypothesis. It is just "smooth complete models exist", the standard textbook form of resolution of singularities. The hypothesis is used in full and nothing else. The writeup's line that "properness of f is used essentially" is presentation: those steps are standard bookkeeping, not new mathematics. Result does rest on an open problem, but only because it is that open problem, so it fails the "restatement or special case" test.
- **NOVELTY: KNOWN.** That resolution implies smooth projective/complete models, and is equivalent to it via Nagata compactification or Chow's lemma, is folklore and has been standard since Hironaka. Arguments that use "Nagata embedding + desingularization" this way appear routinely in the literature (e.g. https://arxiv.org/pdf/2105.11009). Resolution remains open in characteristic p for dimension > 3 (https://arxiv.org/abs/math/0607009, https://en.wikipedia.org/wiki/Resolution_of_singularities). I ran one search: "resolution of singularities positive characteristic equivalent proper varieties Nagata compactification smooth projective model birational". It found nothing presenting this as a new consequence.
- **Verdict.** Not worth keeping. It is a disguised restatement of the hypothesis.

Sources:
- [arXiv 2105.11009](https://arxiv.org/pdf/2105.11009)
- [arXiv math/0607009](https://arxiv.org/abs/math/0607009)
- [Wikipedia: Resolution of singularities](https://en.wikipedia.org/wiki/Resolution_of_singularities)
