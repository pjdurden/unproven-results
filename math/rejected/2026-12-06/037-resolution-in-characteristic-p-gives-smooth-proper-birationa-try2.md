# Resolution in characteristic p gives smooth proper birational models of proper varieties

- Hypothesis: #37 Resolution of singularities in characteristic p ([file](../../hypotheses/037-resolution-of-singularities-in-characteristic-p.md), [Lean](../../formal/H037.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [037-resolution-in-characteristic-p-gives-smooth-proper-birationa-try2.lean](037-resolution-in-characteristic-p-gives-smooth-proper-birationa-try2.lean)

## Result
Let k be a perfect field of characteristic p > 0, and let X be an integral scheme that is proper over k. Then X is birational to a smooth, proper, integral k-scheme Y. Concretely, there are a nonempty open U ⊆ X, an open V ⊆ Y, and an isomorphism V ≅ U of k-schemes.

In characteristic p, dimension ≥ 4, it is open whether every proper variety has a smooth proper birational model. This is the "smooth compactification of a function field" problem, and much of birational geometry in characteristic p depends on it. De Jong's alterations only give a smooth proper Y with a generically finite map to X. They do not give a birational one.

## How it follows from the hypothesis
1. X is proper over k, so the structure map sX is separated, locally of finite type and quasi-compact. That makes X a variety in the sense of the hypothesis.
2. The hypothesis gives a smooth integral k-scheme Y with structure map sY = f ≫ sX, a proper morphism f : Y → X, and a nonempty open U ⊆ X such that f restricted to f⁻¹(U) → U is an isomorphism.
3. Y is proper over k because sY = f ≫ sX is a composition of proper morphisms.
4. Set V = f⁻¹(U) and let e be the inverse-free isomorphism `asIso (f ∣_ U)`. The identity (f ∣_ U) ≫ ι_U = ι_V ≫ f, followed by f ≫ sX = sY, shows that e is compatible with the k-structures. So V and U are isomorphic as k-schemes.

## Why the hypothesis is needed
The conclusion says every proper variety in characteristic p has a smooth proper birational model. This is open in dimension ≥ 4. Two known results each fall short:
- Generic smoothness gives a smooth open piece of X, but that piece is not proper.
- De Jong's alterations give a smooth proper Y, but the map to X is not birational.

The hypothesis supplies a proper birational morphism from a smooth scheme. Because a composition of proper maps is proper, Y is then proper over k. Without resolution, no known argument produces Y in dimension ≥ 4.

```lean
open AlgebraicGeometry CategoryTheory

/-- Every proper integral scheme over a perfect field of characteristic `p > 0`
is birational to a smooth proper integral `k`-scheme: a nonempty open of `X` is
`k`-isomorphic to an open of `Y`. -/
def Result : Prop :=
  ∀ (k : Type) [Field k] [PerfectField k] (p : ℕ), p.Prime → CharP k p →
    ∀ (X : Scheme.{0}) (sX : X ⟶ Spec (CommRingCat.of k)),
      IsIntegral X → IsProper sX → QuasiCompact sX →
      ∃ (Y : Scheme.{0}) (sY : Y ⟶ Spec (CommRingCat.of k)),
        IsIntegral Y ∧ Smooth sY ∧ IsProper sY ∧
        ∃ (U : X.Opens) (V : Y.Opens) (e : (V : Scheme.{0}) ≅ (U : Scheme.{0})),
          (U : Set X).Nonempty ∧ e.hom ≫ U.ι ≫ sX = V.ι ≫ sY
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English matches the Lean Result. X is an integral scheme proper over a perfect field of characteristic p. Y is a smooth, proper, integral k-scheme. There are a nonempty open U ⊆ X, an open V ⊆ Y, and a k-isomorphism V ≅ U. The Lean doesn't say V is nonempty, but that follows from V ≅ U. The `QuasiCompact sX` assumption is redundant once sX is proper. Two small problems in the surrounding text, neither of which changes the claim:
  - "inverse-free isomorphism" is odd wording.
  - "open in dimension ≥ 4" is roughly right. Over a perfect field, regular means smooth, and Cossart–Piltant give regular models up to dimension 3.
- **FROM_WILD: NO.** Result is just the hypothesis applied to a proper X, with the conclusion weakened. Apply the hypothesis to X. Note that Y → X → Spec k is a composition of proper maps, so Y is proper. Then throw away the morphism and keep only the isomorphism over U. That's a two-line instantiation and weakening, with no new idea. Everyone already knows resolution gives smooth proper birational models. Result is still open in dimension ≥ 4, but only because it inherits that from the hypothesis. It shows nothing new about what the wild hypothesis would buy.
- **NOVELTY: KNOWN.** It's standard that resolution implies smooth complete birational models. The weaker birational question (local uniformization / smooth models) is itself a well-known open problem. In dimension ≤ 3 over a perfect field it's settled by Cossart–Piltant (2008–09, 2019), since there regular means smooth.
  - The search also turned up arXiv 2608.20066 (2026), which claims a positive-characteristic resolution. I didn't check it, and it doesn't make this Result new.
- **Verdict:** Not worth keeping. It's a trivial corollary of the hypothesis that just restates it.

Sources:
- [Wikipedia: Resolution of singularities](https://en.wikipedia.org/wiki/Resolution_of_singularities)
- [Cossart, Kyoto conference abstract](https://www.kurims.kyoto-u.ac.jp/~kenkyubu/proj08-mori/confkyoto.pdf)
- [Piltant, Sing2010 slides](https://lmv.math.cnrs.fr/wp-content/uploads/2011/06/pdf_sing2010_piltant.pdf)
- [Cossart–Piltant, arithmetical threefolds, arXiv 1412.0868](https://arxiv.org/pdf/1412.0868)
- [arXiv 2608.20066](https://arxiv.org/pdf/2608.20066)
- [UVa: Resolution of threefolds in positive characteristic I](https://albergueweb1.uva.es/ecsing/index.php/publicaciones/publicaciones-de-investigacion-4/127-resolution-of-singularities-of-threefolds-in-positive-characteristics-i)
