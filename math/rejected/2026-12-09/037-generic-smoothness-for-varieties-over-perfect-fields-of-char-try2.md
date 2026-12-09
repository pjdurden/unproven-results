# Generic smoothness for varieties over perfect fields of characteristic p, with a dense smooth locus

- Hypothesis: #37 Resolution of singularities in characteristic p ([file](../../hypotheses/037-resolution-of-singularities-in-characteristic-p.md), [Lean](../../formal/H037.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [037-generic-smoothness-for-varieties-over-perfect-fields-of-char-try2.lean](037-generic-smoothness-for-varieties-over-perfect-fields-of-char-try2.lean)

## Result
Let k be a perfect field of characteristic p > 0. Let X be an integral, separated scheme of finite type over k. Then every nonempty open subset V of X contains a nonempty open subset U that is smooth over k. In other words, the smooth locus of X is dense, and it meets every nonempty open set.

## How it follows from the hypothesis
1. Apply the hypothesis to X. This gives a smooth integral k-scheme Y, a proper k-morphism f : Y → X with f ≫ sX = sY, and a nonempty open U of X such that the restriction f⁻¹(U) → U is an isomorphism.
2. Write U → X as the inverse of that restriction, followed by f⁻¹(U) → U → X. By `morphismRestrict_ι`, the map f⁻¹(U) → U → X equals f⁻¹(U) → Y → X. So U → X → Spec k equals the inverse isomorphism, then the open immersion f⁻¹(U) → Y, then sY.
3. Isomorphisms and open immersions are smooth, sY is smooth, and smooth maps are closed under composition. So U is smooth over k.
4. X is integral, so it is irreducible. Two nonempty open subsets of an irreducible space intersect, so U ∩ V is nonempty.
5. U ∩ V → X factors as the open immersion U ∩ V → U followed by U → X. Combined with step 3, U ∩ V is smooth over k and lies inside V.

## Why the hypothesis is needed
Generic smoothness over a perfect field normally takes real commutative algebra. You need to show the function field is separably generated over k, then use the Jacobian criterion to spread smoothness from the generic point to an open set. Mathlib has none of this for schemes of finite type over a field. In the argument above, a smooth birational model does all of that work. The isomorphism over U moves smoothness from Y to an open part of X, and irreducibility makes that open part dense. Only formal facts about open immersions, isomorphisms and irreducible spaces are used beyond the hypothesis.

```lean
open AlgebraicGeometry CategoryTheory

/-- The smooth locus of a variety over a perfect field of characteristic `p > 0`
is dense: every nonempty open subset contains a nonempty open subset that is
smooth over `k`. -/
def Result : Prop :=
  ∀ (k : Type) [Field k] [PerfectField k] (p : ℕ), p.Prime → CharP k p →
    ∀ (X : Scheme.{0}) (sX : X ⟶ Spec (CommRingCat.of k)),
      IsIntegral X → LocallyOfFiniteType sX → QuasiCompact sX → IsSeparated sX →
      ∀ V : X.Opens, (V : Set X).Nonempty →
        ∃ U : X.Opens, U ≤ V ∧ (U : Set X).Nonempty ∧ Smooth (U.ι ≫ sX)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English and the Lean `Result` say the same thing. Both take a perfect field k of characteristic p > 0 and an integral, separated scheme X of finite type over k. Finite type is written in Lean as LocallyOfFiniteType plus QuasiCompact. Both then say every nonempty open V contains a nonempty open U ≤ V with U → Spec k smooth. The English adds "the smooth locus is dense", which follows directly from the statement and claims nothing extra.
- **Not from the wild part.** `Result` is generic smoothness over a perfect field, a standard textbook fact. Stacks Project Lemma 33.25.8 says that for a reduced scheme locally of finite type over a perfect field, the smooth locus is a dense open set. Hartshorne II.8.16 and the Wikipedia article on smooth schemes say the same: every variety over a perfect field is generically smooth. The hypothesis, resolution of singularities in characteristic p, is only used for one weak consequence: X has a smooth birational model. A smooth model existing over a dense open set is the trivial part of resolution and is already known. The hard part is getting a proper map in every dimension, and the derivation never uses properness. This is a weak special case of the hypothesis. The derivation's own "Why the hypothesis is needed" section admits the hypothesis only stands in for commutative algebra that Mathlib is missing. That is a formalisation gap, not a mathematical dependence on the open conjecture.
- **Novelty.** The result is classical, with no new content. One search, "smooth locus dense variety over perfect field generic smoothness stacks project", found it directly.
- **Verdict: don't keep.** The result is known mathematics, and the hypothesis is used only in a trivial way.

Sources:
- [Stacks Project, Tag 056V (Lemma 33.25.8 and surrounding section)](https://stacks.math.columbia.edu/tag/056V)
- [Stacks Project, Tag 04QM](https://stacks.math.columbia.edu/tag/04QM)
- [Wikipedia: Smooth scheme](https://en.wikipedia.org/wiki/Smooth_scheme)
