# Every variety over a perfect field of positive characteristic is the image of a proper surjective morphism from a smooth variety

- Hypothesis: #37 Resolution of singularities in characteristic p ([file](../../hypotheses/037-resolution-of-singularities-in-characteristic-p.md), [Lean](../../formal/H037.lean))
- Date: 2026-12-01
- Status: REJECTED
- Lean: [037-every-variety-over-a-perfect-field-of-positive-characteristi-try2.lean](037-every-variety-over-a-perfect-field-of-positive-characteristi-try2.lean)

## Result
Let k be a perfect field of characteristic p > 0 and let X be a variety over k (integral, separated, of finite type). Then there is a smooth integral k-scheme Y that is itself a variety (quasi-compact and separated over k), together with a proper k-morphism f : Y → X that is surjective on points. Every variety is therefore dominated by a smooth variety through a proper surjection. This is the kind of statement that de Jong's alteration theorem gives without the hypothesis, and neither that theorem nor any substitute for it is in Mathlib.

## How it follows from the hypothesis
1. Apply the hypothesis to X. This gives a smooth integral Y, a structure map sY = f ≫ sX, a proper f : Y → X, and a nonempty open U ⊆ X over which f restricts to an isomorphism f⁻¹(U) → U.
2. Y is a variety. sY = f ≫ sX is quasi-compact and separated because both f and sX are. A proper morphism is separated and universally closed, and so it is also quasi-compact.
3. U lies in the image of f. The restriction f⁻¹(U) → U is an isomorphism, so it is surjective. Take a point x of U and a preimage y' of x. Then `morphismRestrict_base_coe` shows f(y') = x.
4. The image of f is dense. X is integral, hence irreducible, so the nonempty open U is dense. The image contains U, so it is dense too.
5. The image of f is closed. f is proper, hence universally closed, hence a closed map, so its range is closed.
6. A set that is both closed and dense is everything, so f is surjective.

## Why the hypothesis is needed
Without the hypothesis, the only proof of this statement is de Jong's theory of alterations, which is a deep result and absent from Mathlib. The easy constructions do not work. The generically smooth open subset of X is smooth but not proper over X, and its inclusion misses the singular locus. The normalization is proper and surjective but generally not smooth. Producing something that is smooth and proper over X at the same time, and covers every point of X, is exactly what the resolution hypothesis provides. Properness, through the closed-map property, combined with the birational isomorphism over a dense open is what forces surjectivity.

```lean
open AlgebraicGeometry CategoryTheory

/-- Every variety over a perfect field of characteristic `p > 0` is the image of a
proper surjective morphism from a smooth variety over the same field. -/
def Result : Prop :=
  ∀ (k : Type) [Field k] [PerfectField k] (p : ℕ), p.Prime → CharP k p →
    ∀ (X : Scheme.{0}) (sX : X ⟶ Spec (CommRingCat.of k)),
      IsIntegral X → LocallyOfFiniteType sX → QuasiCompact sX → IsSeparated sX →
      ∃ (Y : Scheme.{0}) (sY : Y ⟶ Spec (CommRingCat.of k)) (f : Y ⟶ X),
        IsIntegral Y ∧ Smooth sY ∧ QuasiCompact sY ∧ IsSeparated sY ∧
          f ≫ sX = sY ∧ IsProper f ∧ Function.Surjective f
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: Not worth keeping. The Result is de Jong's alteration theorem (1996) with some of its conclusions dropped, so it does not need the open resolution hypothesis.

- **Match.** The English statement says exactly what the Lean `Result` says. X is integral and separated, and "locally of finite type" plus "quasi-compact" gives finite type. Y is integral and smooth, and quasi-compact and separated over k, so Y is a variety. f is a k-morphism that is proper and surjective on points. The English adds nothing beyond that.
- **Where the hypothesis is used.** It is used only to get some smooth Y with a proper, dominant map to X. Properness then makes the map surjective. De Jong's theorem already gives this unconditionally. For any variety X over a field k there is an alteration Y → X, meaning a proper, dominant, generically finite map from a regular Y. When k is perfect, Y can be taken smooth over k, and even quasi-projective. A proper map that is dominant onto an irreducible X is surjective, which is the same closed-plus-dense argument as steps 4–6. So the Result follows from known mathematics. The fact that de Jong's theorem is missing from Mathlib only means the Lean proof needs an axiom somewhere. It does not make the Result depend on the open problem. The write-up itself admits that "de Jong's alteration theorem gives [this] without the hypothesis". On top of that, the derivation uses the hypothesis trivially: it applies it once and then discards birationality, the part that actually makes it an open problem.
- **Novelty.** This is the standard statement of de Jong's theorem over a perfect field. Bhatt–Snowden (Theorem 2.6) and Geisser (Theorem 2.1) both state that the source can be smooth projective, or smooth with a generically étale map, when k is perfect.
- **Search.** One query: "de Jong alterations theorem smooth variety proper surjective generically finite perfect field".

Sources:
- [de Jong, Smoothness, semi-stability and alterations, Publ. Math. IHÉS 83 (1996)](https://www.numdam.org/item/PMIHES_1996__83__51_0.pdf)
- [numdam copy](https://numdam.org/item/10.1007/BF02698644.pdf)
- [Geisser survey on de Jong's theorem](https://www2.rikkyo.ac.jp/web/geisser/dejong.pdf)
- [Bhatt–Snowden, alterations note](https://public.websites.umich.edu/~bhattb/math/alterationsepsilon.pdf)
- [Stacks bibliography: alterations](https://stacks.math.columbia.edu/bibliography/alterations)
- [arXiv 1810.06481 (usage example)](https://arxiv.org/pdf/1810.06481)
