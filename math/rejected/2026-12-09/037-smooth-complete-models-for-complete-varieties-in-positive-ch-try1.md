# Smooth complete models for complete varieties in positive characteristic

- Hypothesis: #37 Resolution of singularities in characteristic p ([file](../../hypotheses/037-resolution-of-singularities-in-characteristic-p.md), [Lean](../../formal/H037.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [037-smooth-complete-models-for-complete-varieties-in-positive-ch-try1.lean](037-smooth-complete-models-for-complete-varieties-in-positive-ch-try1.lean)

## Result
Let k be a perfect field of characteristic p > 0 and let X be a complete variety over k, meaning an integral scheme that is proper over k. Then X has a smooth complete birational model. More precisely, there is an integral k-scheme Y that is both smooth and proper over k, together with a k-morphism Y → X that is an isomorphism over some nonempty open subset of X.

This is the existence of smooth proper birational models in every dimension. In characteristic p it is known only in low dimensions. For any function field over k that has a complete model, it would give a "smooth compactification" of that function field.

## How it follows from the hypothesis
1. Start with a complete variety X over k, with structure map sX : X → Spec k. Properness of sX gives that it is locally of finite type and separated, and we also assume it is quasi-compact. So X satisfies the conditions of the Hypothesis.
2. The Hypothesis gives a smooth integral k-scheme Y, with structure map sY, and a proper birational morphism f : Y → X with f ≫ sX = sY.
3. sY is equal to f ≫ sX, which is a composition of two proper morphisms. Proper morphisms are stable under composition, so sY is proper. This makes Y a smooth, proper, integral k-scheme.
4. The birationality witness for f carries over unchanged. Together, these give the Result.

## Why the hypothesis is needed
The Result only assumes that X is proper. It concludes that some smooth proper variety maps birationally onto X. Over a perfect field of characteristic p, no known method produces such a model once the dimension is 4 or more. Nagata compactification together with local uniformization or alteration techniques only gives regular alterations of degree greater than 1 (de Jong), not birational smooth models. So the smoothness and properness of Y together with birationality of Y → X can only come from the resolution statement. Composing with sX is what turns "proper over X" into "proper over k", and that is what makes Y a complete smooth model.

```lean
open AlgebraicGeometry CategoryTheory

/-- Every complete (proper) variety over a perfect field of characteristic `p > 0`
has a smooth proper birational model mapping to it. -/
def Result : Prop :=
  ∀ (k : Type) [Field k] [PerfectField k] (p : ℕ), p.Prime → CharP k p →
    ∀ (X : Scheme.{0}) (sX : X ⟶ Spec (CommRingCat.of k)),
      IsIntegral X → QuasiCompact sX → IsProper sX →
      ∃ (Y : Scheme.{0}) (sY : Y ⟶ Spec (CommRingCat.of k)) (f : Y ⟶ X),
        IsIntegral Y ∧ Smooth sY ∧ IsProper sY ∧ f ≫ sX = sY ∧
          IsBirationalMorphism f
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English says the same thing as the Lean Result. It has a perfect field k of characteristic p > 0 and an integral X that is proper over k (the extra quasi-compact assumption is redundant, since proper already implies it). It concludes there is an integral Y that is smooth and proper over k, with a k-morphism Y → X that is an isomorphism over a nonempty open subset. Remarks like "known only in low dimensions" are commentary, not part of the claim.
- **From the wild part.** The Result is the Hypothesis restricted to complete X. The only extra step is that a composite of proper maps (f, then X → Spec k) is proper. Apart from properness, which is standard, it is just a special case of the Hypothesis, so it is a NO under the rubric. Proper varieties are not an easier case in any useful sense: the open problem is the same, because Nagata compactification reduces the general case to the proper one anyway. So the hypothesis is used whole. Nothing new is added; it is a weaker version of the same open problem. The write-up's "Why the hypothesis is needed" section says exactly this (only resolution gives it), which confirms that it is a special case.
- **Novelty.** "Every complete variety has a smooth complete birational model" is the standard form of resolution of singularities for proper varieties in characteristic p. It is known in dimension ≤ 3: Abhyankar for threefolds when p > 5, Cossart–Piltant over any perfect field. It is open in dimension ≥ 4. As a consequence of resolution it is folklore, not a new result.
- **Searches.** I ran one search: "resolution of singularities positive characteristic projective variety smooth projective birational model dimension 3 Cossart Piltant". The search also returned arXiv 2608.20066, which claims resolution in positive characteristic. I have not checked it, and it does not change these verdicts.
- **Sources:**
  - [Cossart–Piltant, arXiv:1412.0868](https://arxiv.org/pdf/1412.0868)
  - [Cutkosky, arXiv:math/0606530](https://arxiv.org/pdf/math/0606530v3)
  - [Cossart, Kyoto talk](https://www.kurims.kyoto-u.ac.jp/~kenkyubu/proj08-mori/confkyoto.pdf)
  - [Piltant slides](https://lmv.math.cnrs.fr/wp-content/uploads/2011/06/pdf_sing2010_piltant.pdf)
  - [arXiv:1712.00980, Thm 6.3](https://arxiv.org/pdf/1712.00980)
  - [Hauser–Perlega survey](https://ems.press/content/serial-article-files/48936)
  - [Wikipedia: Resolution of singularities](https://en.wikipedia.org/wiki/Resolution_of_singularities)
  - [arXiv:2608.20066](https://arxiv.org/pdf/2608.20066)
- **Verdict.** Not worth keeping. It is a trivial special case of the hypothesis.
