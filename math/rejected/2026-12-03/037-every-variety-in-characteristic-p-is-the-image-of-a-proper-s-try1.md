# Every variety in characteristic p is the image of a proper surjective map from a smooth variety

- Hypothesis: #37 Resolution of singularities in characteristic p ([file](../../hypotheses/037-resolution-of-singularities-in-characteristic-p.md), [Lean](../../formal/H037.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [037-every-variety-in-characteristic-p-is-the-image-of-a-proper-s-try1.lean](037-every-variety-in-characteristic-p-is-the-image-of-a-proper-s-try1.lean)

## Result
Let k be a perfect field of characteristic p > 0. Let X be a variety over k, meaning an integral, separated scheme of finite type over k. Then there is a smooth integral k-scheme Y and a proper k-morphism f : Y → X that is surjective on points. Every point of X lies in the image of f. This includes every closed point and the generic point of every subvariety.

## How it follows from the hypothesis
1. Apply the hypothesis to X. This gives a smooth integral k-scheme Y and a proper k-morphism f : Y → X. It also gives a nonempty open U ⊆ X such that the restriction f⁻¹(U) → U is an isomorphism.
2. U lies in the image of f. Take x in U and pull it back along the inverse of the isomorphism f⁻¹(U) → U. Push that point into Y through the inclusion of f⁻¹(U). The identity (f|_U) ≫ ι_U = ι_{f⁻¹U} ≫ f shows that this point of Y maps to x.
3. The image of f is closed. A proper morphism is universally closed, so its underlying map is closed.
4. X is integral, so its underlying space is irreducible. A nonempty open subset of an irreducible space is dense, so U is dense.
5. The image of f is a closed set containing the dense set U. So it contains the closure of U, which is all of X. Therefore f is surjective.

## Why the hypothesis is needed
The result puts no condition on the singularities of X. It asks for a smooth source that maps properly onto all of X, including its most singular points.

- Without resolution, such a source can only be built from separate deep results such as de Jong's alterations, and those are not available here.
- A smooth open subset of X does not work, because its image misses the singular locus.
- X itself does not work, because X need not be smooth.

The hypothesis supplies the smooth proper model. The argument above then turns "isomorphism over a dense open" into "hits every point". It uses only that proper maps are closed and that X is irreducible.

```lean
open AlgebraicGeometry CategoryTheory

/-- Every variety over a perfect field of positive characteristic is the image
of a proper surjective morphism from a smooth integral variety. -/
def Result : Prop :=
  ∀ (k : Type) [Field k] [PerfectField k] (p : ℕ), p.Prime → CharP k p →
    ∀ (X : Scheme.{0}) (sX : X ⟶ Spec (CommRingCat.of k)),
      IsIntegral X → LocallyOfFiniteType sX → QuasiCompact sX → IsSeparated sX →
      ∃ (Y : Scheme.{0}) (sY : Y ⟶ Spec (CommRingCat.of k)) (f : Y ⟶ X),
        IsIntegral Y ∧ Smooth sY ∧ f ≫ sX = sY ∧ IsProper f ∧
          ∀ x : X, ∃ y : Y, f.base y = x
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English claim matches the Lean `Result`. Both say: for every integral, separated, finite-type X over a perfect field of characteristic p > 0, there is a smooth integral k-scheme Y with a proper k-morphism f : Y → X that is surjective on points. "Variety" for Y is fine. A proper map to a quasi-compact X makes Y quasi-compact, and smoothness gives finite type, so the Lean statement carries no hidden extra or missing condition. The line about generic points of subvarieties is already covered by "every point".
- **FROM_WILD: NO.** `Result` is known mathematics without the hypothesis. It is a direct corollary of de Jong's alterations theorem, *Smoothness, semi-stability and alterations*, Publ. Math. IHÉS 83 (1996), Thm 4.1. That theorem says every variety X over a field k has an alteration X′ → X, meaning a proper, surjective, generically finite map from an integral X′. When k is perfect, X′ can be taken smooth over k, and even quasi-projective and generically étale. That is exactly a smooth integral Y with a proper surjection onto X. The submission's own "Why the hypothesis is needed" section names de Jong's alterations as an alternative route and then sets them aside as "not available here". That restricts what the Lean library has, not what mathematics knows, so the hypothesis is not doing real work. The argument from the hypothesis is also routine: a proper map is closed, and it is an isomorphism over a dense open, so it is surjective. That takes a weak consequence of resolution (dropping "birational") which is already known unconditionally. In effect it is a special case that has already been proved.
- **NOVELTY: KNOWN.** This is a standard result from 1996. Secondary sources I found state the perfect-field smooth case (Geisser's survey and an arXiv paper). I did not read the exact wording of Thm 4.1 in the original paper.
- **Verdict:** Not worth keeping. The proof is correct, but the result is already known, and the open part of the hypothesis (birationality in characteristic p, dimension ≥ 4) is never used.

Sources:
- [de Jong, Smoothness, semi-stability and alterations (Numdam)](https://www.numdam.org/item/PMIHES_1996__83__51_0)
- [PDF](https://www.numdam.org/item/PMIHES_1996__83__51_0.pdf)
- [Stacks Project bibliography entry](https://stacks.math.columbia.edu/bibliography/alterations)
- [Geisser notes on de Jong](https://www2.rikkyo.ac.jp/web/geisser/dejong.pdf)
- [arXiv 1705.00789](https://arxiv.org/pdf/1705.00789)
