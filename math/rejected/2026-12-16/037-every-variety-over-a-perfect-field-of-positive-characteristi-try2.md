# Every variety over a perfect field of positive characteristic is a closed surjective topological quotient of a smooth variety

- Hypothesis: #37 Resolution of singularities in characteristic p ([file](../../hypotheses/037-resolution-of-singularities-in-characteristic-p.md), [Lean](../../formal/H037.lean))
- Date: 2026-12-16
- Status: REJECTED
- Lean: [037-every-variety-over-a-perfect-field-of-positive-characteristi-try2.lean](037-every-variety-over-a-perfect-field-of-positive-characteristi-try2.lean)

## Result

For every perfect field `k` of characteristic `p > 0` and every variety `X` over `k` (integral, separated, of finite type), there is a *smooth integral* `k`-variety `Y` and a `k`-morphism `f : Y ⟶ X` such that

* `f` is surjective on points,
* `f` is a closed map, and
* a subset `S ⊆ X` is closed exactly when `f.base ⁻¹' S` is closed in `Y`.

So the Zariski topology of an arbitrary characteristic-`p` variety, however singular, is the quotient topology of the Zariski topology of a smooth irreducible variety. Properness and birationality are not mentioned in the conclusion, and `Y` is required to be integral, so one cannot cheat by gluing smooth charts into a disconnected or reducible scheme.

## How it follows from the hypothesis

1. Apply the hypothesis to `X`: get a smooth integral `Y`, a structure morphism `sY` with `f ≫ sX = sY`, a proper `f : Y ⟶ X`, and a nonempty open `U ⊆ X` over which `f` restricts to an isomorphism.
2. The base map of an isomorphism of schemes is surjective: hit a point with the base map of the inverse and transport `IsIso.inv_hom_id` through the functor sending a morphism to its value at that point (`base_surjective_of_isIso`).
3. Transport this along `morphismRestrict_base_coe`, which identifies the base map of `f ∣_ U` with `f.base` on the subtype: every point of `U` lies in `Set.range f.base` (`opens_subset_range_of_isIso`).
4. Properness contains universal closedness, and `universallyClosed_eq` together with `MorphismProperty.universally_le` turns this into `IsClosedMap f.base`; hence `Set.range f.base = f.base '' Set.univ` is closed in `X`.
5. `X` is integral, hence irreducible, so the nonempty open `U` is dense. A closed set containing a dense set is everything, so `Set.range f.base = Set.univ`: `f.base` is surjective.
6. Continuity of `f.base` gives one direction of the quotient criterion (`IsClosed.preimage`); closedness plus surjectivity gives the other, since `f.base '' (f.base ⁻¹' S) = S` by `Set.image_preimage_eq`.

## Why the hypothesis is needed

All the content is in steps 1 to 4. Without resolution there is no supply of a smooth *irreducible* `Y` mapping onto a singular `X`. Normalization produces a normal, not smooth, model. Generic smoothness over a perfect field produces only a smooth dense open subscheme, whose inclusion is neither surjective nor closed, and whose preimage criterion fails badly (any closed subset of the open complement has closed, indeed empty, preimage). Gluing smooth charts destroys irreducibility. Properness is what upgrades the dominance coming from birationality into surjectivity and supplies closedness, hence the quotient property; a bare birational map from a smooth variety gives only a dense image. None of the three conclusions can be assembled from any single ingredient alone.

```lean
open AlgebraicGeometry CategoryTheory

/-- `f` exhibits `X` as a closed, surjective topological quotient of `Y`: the base
map is surjective, closed, and a subset of `X` is closed iff its preimage is. -/
def IsClosedTopQuotient {X Y : Scheme.{0}} (f : Y ⟶ X) : Prop :=
  Function.Surjective f.base ∧ IsClosedMap f.base ∧
    ∀ S : Set X, IsClosed S ↔ IsClosed (f.base ⁻¹' S)

/-- Every variety over a perfect field of positive characteristic is a closed,
surjective, topological-quotient image of a smooth integral variety: the Zariski
topology of an arbitrary characteristic `p` variety is the quotient topology
coming from a smooth one. -/
def Result : Prop :=
  ∀ (k : Type) [Field k] [PerfectField k] (p : ℕ), p.Prime → CharP k p →
    ∀ (X : Scheme.{0}) (sX : X ⟶ Spec (CommRingCat.of k)),
      IsIntegral X → LocallyOfFiniteType sX → QuasiCompact sX → IsSeparated sX →
      ∃ (Y : Scheme.{0}) (sY : Y ⟶ Spec (CommRingCat.of k)) (f : Y ⟶ X),
        IsIntegral Y ∧ Smooth sY ∧ f ≫ sX = sY ∧ IsClosedTopQuotient f
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
**Verdict: discard.** The Result is an unconditional, immediate corollary of a 1996 theorem, so it does not need resolution of singularities.

**FROM_WILD**
- De Jong's alterations theorem (Publ. Math. IHÉS 83, 1996, Thm 4.1) holds in every dimension and every characteristic. For any variety X over a field k, there is an integral regular Y and a proper, dominant, generically finite k-morphism f : Y → X.
- If k is perfect, then Y is smooth over k. This is exactly the setting of the Result.
- Proper and dominant implies closed and surjective. A continuous closed surjection is a topological quotient map. That gives every clause of `Result`: Y integral, sY smooth, f ≫ sX = sY, and `IsClosedTopQuotient f`.
- The wild part of the hypothesis is birationality, meaning generic degree 1 rather than generically finite. The proof uses birationality only to get a dense image, and an alteration gives that already. `Result` then drops birationality, which is the only thing separating the open problem from the known theorem.
- The section "Why the hypothesis is needed" is wrong. It says that "without resolution there is no supply of a smooth irreducible Y mapping onto a singular X", but alterations supply exactly that. It considers normalization, generic smoothness and gluing charts, and never mentions alterations.
- The remaining content is general topology: for a continuous map, surjective plus closed already implies the third clause of `IsClosedTopQuotient`, so that clause adds nothing.

**MATCH**
- The core statement agrees, but the English says slightly more than the Lean. It promises a smooth integral "k-variety" Y, with variety defined there as integral, separated and of finite type.
- `Result` only asserts `IsIntegral Y` and `Smooth sY`. Smooth gives locally of finite type, not quasi-compact or separated.
- Those two properties do hold for the Y built in the proof, because f is proper, but they are not in the formal conclusion. This is easy to fix, but under the strict "no more" test the answer is NO.

**NOVELTY**
- I ran two web searches, one for de Jong's theorem over perfect fields and one for the "topological quotient of a smooth variety" wording. I also checked the Wikipedia page cited as the source.
- I did not find the exact "topological quotient" phrasing in print. I count it as KNOWN because it follows in one line from a published theorem that is strictly stronger.
- I relied on search excerpts and my own knowledge of the theorem, and did not open the 1996 paper itself.
- The cited Wikipedia page itself describes de Jong's result: a dominant proper morphism, preserving dimension, from a regular variety onto any variety X over a field. It calls this strong enough to substitute for resolution for many purposes.

**Sources**
- [de Jong, "Smoothness, semi-stability and alterations"](https://www.numdam.org/item/PMIHES_1996__83__51_0.pdf)
- [Bhatt's note on alterations (perfect field, smooth projective source)](https://public.websites.umich.edu/~bhattb/math/alterationsepsilon.pdf)
- [Annals 186 (2017) paper restating de Jong Thms 4.1 and 7.3, including smoothness over perfect k](https://annals.math.princeton.edu/wp-content/uploads/annals-v186-n1-p03-p.pdf)
- [Alterations and resolution of singularities (survey)](https://arxiv.org/abs/math/9806100)
- [Wikipedia: Resolution of singularities](https://en.wikipedia.org/wiki/Resolution_of_singularities)
