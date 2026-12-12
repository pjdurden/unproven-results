# Resolution in characteristic p gives every variety a nonempty smooth open subvariety

- Hypothesis: #37 Resolution of singularities in characteristic p ([file](../../hypotheses/037-resolution-of-singularities-in-characteristic-p.md), [Lean](../../formal/H037.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [037-resolution-in-characteristic-p-gives-every-variety-a-nonempt-try1.lean](037-resolution-in-characteristic-p-gives-every-variety-a-nonempt-try1.lean)

## Result
Let k be a perfect field of characteristic p > 0 and let X be a variety over k (an integral, separated scheme of finite type over k). Then X has a nonempty open subscheme U whose structure map U → Spec k is smooth. Because X is integral, U is automatically dense. So every such variety is smooth on a dense open set.

## How it follows from the hypothesis
1. Apply the hypothesis to X. This gives a smooth integral k-scheme Y, a proper morphism f : Y → X with f ≫ sX = sY, and a nonempty open U ⊆ X such that the restriction g = f|_U : f⁻¹(U) → U is an isomorphism.
2. Take U as the witness. Nonemptiness comes straight from step 1.
3. Since g is an isomorphism, U.ι ≫ sX = g⁻¹ ≫ (g ≫ U.ι) ≫ sX. This is a `simp` step using associativity and inv_hom_id.
4. The restriction square (`morphismRestrict_ι`) says g ≫ U.ι = ι_{f⁻¹U} ≫ f. Rewrite with it, reassociate, and use f ≫ sX = sY. This gives U.ι ≫ sX = g⁻¹ ≫ ι_{f⁻¹U} ≫ sY.
5. Each factor is smooth:
   - g⁻¹ is an isomorphism, hence an open immersion, hence smooth.
   - ι_{f⁻¹U} is an open immersion, hence smooth.
   - sY is smooth by step 1.
   
   Smooth morphisms are closed under composition, so U.ι ≫ sX is smooth.

## Why the hypothesis is needed
The hypothesis supplies a smooth scheme Y that is isomorphic to X over an open set, and that is where the smoothness comes from. Getting this without the hypothesis means proving generic smoothness for varieties over perfect fields of positive characteristic. That requires showing the function field is separably generated, plus a Jacobian criterion that links separable generation to scheme-level smoothness. Mathlib has neither for schemes of finite type over a field. In the proof below, Lean never looks inside X at all: all of the smoothness is carried over from Y through the birational isomorphism.

```lean
open AlgebraicGeometry CategoryTheory

/-- Generic smoothness in positive characteristic: every variety over a perfect
field of characteristic `p > 0` has a nonempty (hence dense) open subscheme that
is smooth over the base field. -/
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
NOTES: The English statement matches Result: over a perfect field of characteristic p > 0, every variety has a nonempty open U with U → Spec k smooth. The remark that U is automatically dense is a harmless consequence of X being integral. The title line "Resolution … gives …" describes where the proof came from. It does not add anything to the claim.

The Result is classical generic smoothness. A variety over a perfect field is geometrically reduced, so its function field is separably generated, and the smooth locus is open and dense. This holds in every characteristic and every dimension, with no resolution needed. The proof only uses the hypothesis to get a smooth model that is isomorphic to X on an open set. Generic smoothness already supplies exactly that. So the wild part of the hypothesis, a proper smooth model of X, is never used. Properness of f plays no role in the proof at all. The submission itself admits the hypothesis only stands in for a gap in Mathlib ("Mathlib has neither…"). That is a gap in the library, not a reason the hypothesis is needed. The result is a trivial weakening of a known theorem and is not worth keeping.

Sources:
- [Stacks 04QM (Lemma 33.25.7/33.25.8: smooth locus of a reduced scheme over a perfect field is open and dense)](https://stacks.math.columbia.edu/tag/04QM)
- [Stacks 056V](https://stacks.math.columbia.edu/tag/056V)
- [Stacks 0B8X](https://stacks.math.columbia.edu/tag/0B8X)
- [Wikipedia, Smooth scheme ("every variety over a perfect field is generically smooth")](https://en.wikipedia.org/wiki/Smooth_scheme)
