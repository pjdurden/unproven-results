# Every variety over a perfect field of characteristic p contains a nonempty smooth open subset

- Hypothesis: #37 Resolution of singularities in characteristic p ([file](../../hypotheses/037-resolution-of-singularities-in-characteristic-p.md), [Lean](../../formal/H037.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [037-every-variety-over-a-perfect-field-of-characteristic-p-conta-try1.lean](037-every-variety-over-a-perfect-field-of-characteristic-p-conta-try1.lean)

## Result
Let k be a perfect field of characteristic p > 0. Let X be an integral scheme that is separated and of finite type over k. Then X has a nonempty open subscheme U whose structure morphism U → Spec k is smooth. In words, every such variety is smooth over k at the points of some nonempty open set.

## How it follows from the hypothesis
1. Apply the hypothesis to X. This gives a smooth integral k-scheme Y with structure map sY, and a proper birational morphism f : Y → X with f ≫ sX = sY. Birational means there is a nonempty open U of X such that the restriction f|_U : f⁻¹(U) → U is an isomorphism.
2. By the compatibility of restriction with open inclusions (`morphismRestrict_ι`), f|_U followed by the inclusion U → X equals the inclusion f⁻¹(U) → Y followed by f.
3. Since f|_U is invertible, the inclusion U → X followed by sX equals inv(f|_U), then the inclusion f⁻¹(U) → Y, then f ≫ sX. By step 1, f ≫ sX is sY.
4. Each piece of that composite is smooth. The inverse of an isomorphism is an open immersion, so it is smooth. The inclusion of an open subscheme is smooth. sY is smooth by the hypothesis. Smoothness is preserved by composition, so U → Spec k is smooth, and U is nonempty.

## Why the hypothesis is needed
Mathlib has no way to produce smooth points on an arbitrary variety. Doing that directly needs generic smoothness over a perfect field: a separating transcendence basis for the function field, the rank of the Kähler differentials at the generic point, and the Jacobian criterion spread out to an open set. None of this is in Mathlib for schemes. Here the hypothesis supplies the smooth points: the smooth model Y and the open set where f is an isomorphism are carried over to X. This result is classically known as generic smoothness, so it does not decide the open problem. The derivation only shows the hypothesis turning into a concrete geometric statement that Mathlib can verify from it.

```lean
open AlgebraicGeometry CategoryTheory

/-- Every variety over a perfect field of positive characteristic has a nonempty
open subscheme that is smooth over the base field. -/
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
- **Match.** The English says what Result says: k is perfect of characteristic p > 0, X is integral, separated and of finite type over k, and X has a nonempty open U with U → Spec k smooth. The English claims nothing more.
- **From wild.** No. Result is generic smoothness, a standard fact. Over a perfect field the function field of an integral variety is separably generated, so the smooth locus is a dense open. The write-up says so itself ("This result is classically known as generic smoothness, so it does not decide the open problem"). The proof uses the hypothesis only as an outside source of smooth points: the smooth Y and the open set where f is an isomorphism get carried over to X. It never touches the hard part of the conjecture, which is properness of f in dimension ≥ 4. A weaker hypothesis would give the same result: any birational map from a smooth variety, not necessarily proper, or simply generic smoothness itself. So the hypothesis is decorative. What Lean checked is a workaround for a gap in Mathlib, not a consequence of the conjecture.
- **Novelty.** Known. Stacks Project 056V: over a perfect field, the smooth locus of a reduced scheme locally of finite type is a dense open. Stacks 04QM / 0B8X: for a reduced X, geometrically reduced holds exactly when X contains a dense smooth open. Wikipedia, "Smooth scheme": every variety over a perfect field is generically smooth.
- **Verdict.** Not worth keeping. It reformalizes a textbook lemma and says nothing new about resolution of singularities in characteristic p.
- **Sources:** [Stacks 056V](https://stacks.math.columbia.edu/tag/056V), [Stacks 04QM](https://stacks.math.columbia.edu/tag/04QM), [Stacks 0B8X](https://stacks.math.columbia.edu/tag/0B8X), [Wikipedia: Smooth scheme](https://en.wikipedia.org/wiki/Smooth_scheme)
