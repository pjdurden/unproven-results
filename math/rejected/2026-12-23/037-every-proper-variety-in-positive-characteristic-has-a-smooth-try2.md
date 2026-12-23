# Every proper variety in positive characteristic has a smooth proper birational model mapping onto it

- Hypothesis: #37 Resolution of singularities in characteristic p ([file](../../hypotheses/037-resolution-of-singularities-in-characteristic-p.md), [Lean](../../formal/H037.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [037-every-proper-variety-in-positive-characteristic-has-a-smooth-try2.lean](037-every-proper-variety-in-positive-characteristic-has-a-smooth-try2.lean)

## Result
Let k be a perfect field of characteristic p > 0, and let X be a proper variety over k (integral, separated, of finite type and universally closed over k). Then there is a smooth integral k-scheme Y that is itself proper over k, together with a k-morphism f : Y → X that is an isomorphism over some nonempty open subset of X. So every complete variety in characteristic p is birational to a smooth complete variety, and that variety dominates it by a morphism.

## How it follows from the hypothesis
1. Start from the data in Result: k, p, X, the structure map sX, and the facts that X is integral and sX is locally of finite type, quasi-compact, separated and universally closed.
2. Apply the Hypothesis to X. This needs only the first four facts. It gives a smooth integral Y, a structure map sY, and f : Y → X with f ≫ sX = sY, f proper, and f an isomorphism over a nonempty open U of X.
3. Put the separatedness, universal closedness and finite type of sX together to show that sX is proper.
4. Proper morphisms are closed under composition, so f ≫ sX is proper. Rewriting with f ≫ sX = sY shows that sY is proper. So Y is a smooth, integral, proper k-scheme.
5. Keep the birational data from step 2 unchanged, written out as an open U with U nonempty and the restriction of f over U an isomorphism.

## Why the hypothesis is needed
Each partial version of Result is known on its own. None gives all three properties (smooth, proper over k, birational to X) together:
- Generic smoothness over a perfect field gives a smooth open subvariety of X. It is birational to X but not proper.
- X itself is proper and birational to X, but it is singular.
- de Jong's alterations give a smooth proper Y over k with a proper surjective map to X. That map is only generically finite, not birational. This is exactly why the earlier result was rejected, and here birationality is kept as part of the conclusion.

A smooth proper birational model of an arbitrary proper variety in characteristic p is known only in low dimension (curves, surfaces, and threefolds by work of Abhyankar and of Cossart and Piltant). It is open from dimension 4 on. In Result it comes from the birational part of the Hypothesis, combined with the fact that proper morphisms compose. Function fields of proper varieties include every finitely generated extension of k that has a proper model. So the Result says every such field is the function field of a smooth proper k-variety. That is the setting in which birational invariants such as plurigenera, Hodge-Witt numbers and the Albanese are defined and compared.

```lean
open AlgebraicGeometry CategoryTheory

/-- Every proper variety over a perfect field of positive characteristic has a
smooth proper model: a smooth integral `k`-scheme `Y`, proper over `k`, with a
`k`-morphism `Y ⟶ X` that is an isomorphism over a nonempty open of `X`. -/
def Result : Prop :=
  ∀ (k : Type) [Field k] [PerfectField k] (p : ℕ), p.Prime → CharP k p →
    ∀ (X : Scheme.{0}) (sX : X ⟶ Spec (CommRingCat.of k)),
      IsIntegral X → LocallyOfFiniteType sX → QuasiCompact sX → IsSeparated sX →
      UniversallyClosed sX →
      ∃ (Y : Scheme.{0}) (sY : Y ⟶ Spec (CommRingCat.of k)) (f : Y ⟶ X),
        IsIntegral Y ∧ Smooth sY ∧ IsProper sY ∧ f ≫ sX = sY ∧
          ∃ U : X.Opens, (U : Set X).Nonempty ∧ IsIso (morphismRestrict f U)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English says what Result says. "Mapping onto it" is implied: a proper map with dense image is surjective. The background claims are accurate. Curves and surfaces are classical. Threefolds were done by Abhyankar for p > 5 and by Cossart–Piltant in every characteristic. Dimension 4 and up is open.
- **From the wild part: no.** Result is the Hypothesis restricted to proper X. The only step added is that proper morphisms compose (step 4), which is trivial. So it is a special case, and the hard part, resolving singularities in dimension 4 and up, is assumed rather than used. In fact the two are equivalent by a standard argument. Given the Hypothesis, Result follows as above. Given Result, take a Nagata compactification of X, resolve it, and restrict to the preimage of X. That gives a smooth Y with a proper birational map onto X, which is the Hypothesis. So Result is the usual "smooth complete model" form of the same open conjecture, not a consequence of it.
- **Novelty: known.** This is the standard statement of the resolution conjecture in characteristic p, and no proof is known from dimension 4 on. The "why the hypothesis is needed" section correctly explains why weaker known results (generic smoothness, de Jong's alterations) don't suffice, but that does not make Result new. Not worth keeping.

Sources:
- [Wikipedia: Resolution of singularities](https://en.wikipedia.org/wiki/Resolution_of_singularities)
- [Wikipedia: Local uniformization](https://en.wikipedia.org/wiki/Local_uniformization)
- [Cossart–Piltant, resolution for quasi-excellent schemes of dimension 3 in any characteristic (arXiv 1412.0868)](https://arxiv.org/pdf/1412.0868)
- [Cutkosky, short proof for threefolds in characteristic > 5 (arXiv math/0606530)](https://arxiv.org/abs/math/0606530)
- [Cossart–Piltant, Resolution of threefolds in positive characteristic I](https://albergueweb1.uva.es/ecsing/index.php/publicaciones/publicaciones-de-investigacion-4/127-resolution-of-singularities-of-threefolds-in-positive-characteristics-i)
- [Cossart's Kyoto talk on why the maximal contact method fails in characteristic p](https://www.kurims.kyoto-u.ac.jp/~kenkyubu/proj08-mori/confkyoto.pdf)
