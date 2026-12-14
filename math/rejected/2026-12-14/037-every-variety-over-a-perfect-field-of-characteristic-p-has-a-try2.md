# Every variety over a perfect field of characteristic p has a nonempty open subscheme that is smooth over k

- Hypothesis: #37 Resolution of singularities in characteristic p ([file](../../hypotheses/037-resolution-of-singularities-in-characteristic-p.md), [Lean](../../formal/H037.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [037-every-variety-over-a-perfect-field-of-characteristic-p-has-a-try2.lean](037-every-variety-over-a-perfect-field-of-characteristic-p-has-a-try2.lean)

## Result
Let k be a perfect field of characteristic p > 0. Let X be an integral, separated scheme of finite type over k. Then X has a nonempty open subscheme U such that U is smooth over k.

The statement is about one variety and one open subset of it. It does not mention any modification of X, any resolution, or any properness or birationality. The conclusion is that the singular points of X never fill the whole variety: the smooth points form a nonempty open set.

## How it follows from the hypothesis
1. Apply the hypothesis to X. This gives a smooth integral k-scheme Y with structure map sY, and a morphism f : Y ⟶ X with f ≫ sX = sY. It also gives a nonempty open U of X such that the restriction f|_U : f⁻¹(U) ⟶ U is an isomorphism. Properness of f is not needed.
2. The restriction square `morphismRestrict_ι` gives f|_U ≫ U.ι = (f⁻¹(U)).ι ≫ f. Since f|_U is invertible, U.ι ≫ sX = inv(f|_U) ≫ (f⁻¹(U)).ι ≫ f ≫ sX.
3. By step 1, f ≫ sX = sY. So the structure map of U factors as U.ι ≫ sX = inv(f|_U) ≫ (f⁻¹(U)).ι ≫ sY.
4. Each factor is smooth. The inverse of an isomorphism is an open immersion, so it is smooth. The inclusion of the open f⁻¹(U) into Y is an open immersion, so it is smooth. sY is smooth by step 1. Smooth morphisms are closed under composition, so U ⟶ Spec k is smooth, and U is nonempty by step 1.

## Why the hypothesis is needed
Mathlib has no generic smoothness theorem. It has no statement that a reduced scheme of finite type over a perfect field is smooth on a dense open. It also has no Jacobian criterion that applies to an arbitrary integral scheme of finite type, and no separable-generation result tying function fields to smoothness. Under the rules here, the only way to get any smooth point at all on an arbitrary variety is the smooth model Y that the hypothesis provides. The birational isomorphism then moves Y's smoothness onto an open piece of X.

This is not a special case of the hypothesis, because the conclusion says nothing about any map Y ⟶ X. It is a statement about X alone, obtained by carrying smoothness from the resolution back along the isomorphism over U.

To be candid about novelty: outside Lean this statement is classically known by other means. It is the generic smoothness of varieties over perfect fields. Its value here is that it is a real geometric consequence with a multi-step derivation, and Mathlib cannot reach it any other way.

```lean
open AlgebraicGeometry CategoryTheory

/-- Generic smoothness: every variety over a perfect field of characteristic
`p > 0` contains a nonempty open subscheme that is smooth over the field. -/
def Result : Prop :=
  ∀ (k : Type) [Field k] [PerfectField k] (p : ℕ), p.Prime → CharP k p →
    ∀ (X : Scheme.{0}) (sX : X ⟶ Spec (CommRingCat.of k)),
      IsIntegral X → LocallyOfFiniteType sX → QuasiCompact sX → IsSeparated sX →
      ∃ U : X.Opens, (U : Set X).Nonempty ∧ Smooth (U.ι ≫ sX)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English statement says exactly what `Result` says. Let k be perfect with char p > 0 and X integral, separated and of finite type over k. Then some nonempty open U ⊆ X is smooth over k. It doesn't claim anything extra.
- **Doesn't depend on the open part of the hypothesis.** The derivation never uses the hard part of resolution. It drops properness and only needs a smooth Y that is birational to X. Even that is far more than needed. Generic smoothness over a perfect field is standard: the smooth locus of a reduced scheme of finite type over a perfect field is open and dense. Its proof only uses that the function field is separably generated over a perfect field. This holds in every dimension and every characteristic, so Result is unconditionally true.
- **"Mathlib can't do it" doesn't make it non-trivial.** The argument that the hypothesis is needed because Mathlib lacks a generic smoothness theorem is about what the library contains, not about the mathematics. A gap in Mathlib doesn't make a classical theorem depend on an open conjecture. Here the hypothesis just stands in for a missing textbook lemma.
- **Weaker than the hypothesis.** Result is strictly weaker than the hypothesis: it's what you get by forgetting most of the conclusion. The authors themselves admit it is "classically known by other means."
- **Verdict:** don't keep it. It's a correct but decorative use of an open conjecture to reach a textbook fact.
- **Search:** one search, "variety over perfect field smooth locus nonempty open generic smoothness". Sources:
  - [Stacks Project, Tag 0B8X](https://stacks.math.columbia.edu/tag/0B8X) (Lemma 33.25.8: the smooth locus is dense open for locally algebraic reduced schemes over a perfect field)
  - [Stacks Project, Tag 04QM](https://stacks.math.columbia.edu/tag/04QM)
  - [Wikipedia: Smooth scheme](https://en.wikipedia.org/wiki/Smooth_scheme) ("every variety over a perfect field is generically smooth")
  - [arXiv 2405.02209](https://arxiv.org/pdf/2405.02209), which uses the result as standard
  - [arXiv 1202.6604](https://arxiv.org/pdf/1202.6604)
