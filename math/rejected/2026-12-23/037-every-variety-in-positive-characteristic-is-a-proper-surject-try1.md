# Every variety in positive characteristic is a proper surjective image of a smooth variety

- Hypothesis: #37 Resolution of singularities in characteristic p ([file](../../hypotheses/037-resolution-of-singularities-in-characteristic-p.md), [Lean](../../formal/H037.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [037-every-variety-in-positive-characteristic-is-a-proper-surject-try1.lean](037-every-variety-in-positive-characteristic-is-a-proper-surject-try1.lean)

## Result
Let k be a perfect field of characteristic p > 0 and let X be a variety over k (integral, separated, of finite type). Then there is a smooth integral k-scheme Y and a proper k-morphism f : Y → X that is surjective on points. So every point of X lies in the image of a smooth variety under a proper map. This covers closed points, non-closed scheme-theoretic points and every singular point.

## How it follows from the hypothesis
1. Apply the Hypothesis to X. This gives a smooth integral Y and a proper k-morphism f : Y → X. It also gives a nonempty open U ⊆ X such that the restriction f⁻¹(U) → U is an isomorphism.
2. U is contained in the image of f. Take x ∈ U and write it as ι_U(y). Set z := inv(y), where inv is the inverse of the restriction. Then the restriction sends z back to y. The identity (restriction) ≫ ι_U = ι_{f⁻¹U} ≫ f then gives x = f(ι_{f⁻¹U}(z)).
3. f is proper, so it is universally closed and therefore a closed map. So its image is a closed subset of X.
4. X is integral, so it is irreducible. A nonempty open subset of an irreducible space is dense, so U is dense.
5. The image of f is closed and contains U, so it contains the closure of U, which is all of X. Hence f is surjective.

## Why the hypothesis is needed
Without the Hypothesis, nothing gives a smooth variety that maps properly onto an arbitrary singular variety in positive characteristic. X does have a smooth dense open subset. But its inclusion into X is not proper, and it misses the singular locus. A proper map from a smooth source that reaches every singular point is the hard global content of resolution. The Hypothesis supplies a proper map from a smooth Y that is an isomorphism over a dense open set. Steps 2 to 5 are a topological argument that turns this into surjectivity over all of X, singular locus included.

```lean
open AlgebraicGeometry CategoryTheory

/-- Every variety over a perfect field of positive characteristic is the image of
a smooth integral variety under a proper surjective morphism over `k`. -/
def Result : Prop :=
  ∀ (k : Type) [Field k] [PerfectField k] (p : ℕ), p.Prime → CharP k p →
    ∀ (X : Scheme.{0}) (sX : X ⟶ Spec (CommRingCat.of k)),
      IsIntegral X → LocallyOfFiniteType sX → QuasiCompact sX → IsSeparated sX →
      ∃ (Y : Scheme.{0}) (sY : Y ⟶ Spec (CommRingCat.of k)) (f : Y ⟶ X),
        IsIntegral Y ∧ Smooth sY ∧ f ≫ sX = sY ∧ IsProper f ∧ Surjective f
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English claim says what Result says. Over a perfect field k of characteristic p > 0, take X integral, separated and of finite type. The claim gives a smooth integral k-scheme Y and a proper k-morphism f : Y → X that is surjective. The remark that this "covers closed points, non-closed points and every singular point" adds nothing beyond surjectivity on the underlying space. The English drops the birational property, and so does Result.
- **From_wild.** No. Result is a known theorem: de Jong's alteration theorem (1996). He proved that every variety X over a field k has an alteration X' → X with X' regular. An alteration is a dominant, proper, generically finite morphism between varieties of the same dimension. It is surjective, because a proper map has closed image and a dominant map has dense image. Over a perfect field, regular means smooth, and X' can be taken integral and quasi-projective. That is exactly what Result asks for. The derivation submitted here uses the hypothesis only to get a proper map that is an isomorphism over a dense open set. It then applies the standard fact that a dominant proper map is surjective. So the hard content of resolution, birationality, is thrown away, and what remains is a statement we have had for about 30 years. The claim's section "Why the hypothesis is needed" says nothing else produces a smooth variety mapping properly onto every singular point. That is false: de Jong's alterations do exactly that. Result is a strictly weaker consequence of the hypothesis, and it is already proved without it.
- **Novelty.** Result is known: it is de Jong's theorem, or an immediate corollary of it. One search: "de Jong alterations smoothness 1996 every variety perfect field smooth alteration proper surjective generically finite".
  - [de Jong, *Smoothness, semi-stability and alterations*, Publ. Math. IHÉS 83 (1996) 51–93](https://www.numdam.org/item/PMIHES_1996__83__51_0). The abstract states that every variety has a regular alteration, and says this is weaker than resolution of singularities.
  - [Stacks Project bibliography entry](https://stacks.math.columbia.edu/bibliography/alterations)
  - [arXiv:1711.09976](https://arxiv.org/pdf/1711.09976). This survey describes de Jong's map as proper, surjective and generically finite onto X, starting from a regular variety.
  - [Bhatt, note on alterations](https://public.websites.umich.edu/~bhattb/math/alterationsepsilon.pdf). This gives the smooth version over a perfect field.
- **Verdict:** not worth keeping. The theorem is true but already known, and the wild hypothesis only decorates it.
