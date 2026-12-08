# Every complete variety over a perfect field of characteristic p has a smooth complete birational model

- Hypothesis: #37 Resolution of singularities in characteristic p ([file](../../hypotheses/037-resolution-of-singularities-in-characteristic-p.md), [Lean](../../formal/H037.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [037-every-complete-variety-over-a-perfect-field-of-characteristi-try1.lean](037-every-complete-variety-over-a-perfect-field-of-characteristi-try1.lean)

## Result
Let `k` be a perfect field of characteristic `p > 0`. Let `X` be an integral `k`-scheme whose structure morphism is proper, so `X` is a complete variety over `k`. Then there is an integral `k`-scheme `Y` with these properties:
- its structure morphism is smooth **and** proper, so `Y` is a smooth complete variety;
- there is a `k`-morphism `Y ⟶ X` that is birational, meaning it is an isomorphism over a nonempty open subset of `X`.

So every complete variety in characteristic `p` would have a smooth complete birational model. This model is the object that birational classification needs: a starting point for minimal model programs, and a place where birational invariants such as plurigenera and the Kodaira dimension can be computed. In dimension at least 4 this is open.

## How it follows from the hypothesis
1. Fix `k`, `p`, and an integral `X` with a proper structure morphism `sX : X ⟶ Spec k`.
2. A proper morphism is locally of finite type and separated. It is also universally closed, which makes it quasi-compact. So `X` meets the hypothesis's definition of a variety: integral, separated and of finite type over `k`.
3. Apply the Hypothesis. It gives an integral `Y`, a smooth `sY : Y ⟶ Spec k`, and a proper birational `f : Y ⟶ X` with `f ≫ sX = sY`.
4. Proper morphisms are closed under composition. Both `f` and `sX` are proper, so `sY = f ≫ sX` is proper. This makes `Y` complete as well as smooth. Integrality, smoothness and birationality come directly from step 3.

## Why the hypothesis is needed
The conclusion says that every complete variety over a perfect field of characteristic `p`, in every dimension, has a smooth complete variety birational to it. In dimensions up to 3 this is known from the work of Abhyankar and of Cossart and Piltant. In dimension 4 and higher it is open.

The known general tools do not give it:
- De Jong's alterations produce smooth complete varieties that map to `X` only generically finitely, not birationally.
- Generic smoothness gives a smooth open piece of `X`, but not a complete one.

Compactifying that smooth open piece puts singularities back at the boundary. Removing them is exactly the resolution problem. In the proof, the whole smooth, birational model comes from the Hypothesis; the only other ingredient is that proper morphisms compose.

```lean
open AlgebraicGeometry CategoryTheory

def Result : Prop :=
  ∀ (k : Type) [Field k] [PerfectField k] (p : ℕ), p.Prime → CharP k p →
    ∀ (X : Scheme.{0}) (sX : X ⟶ Spec (CommRingCat.of k)),
      IsIntegral X → IsProper sX →
      ∃ (Y : Scheme.{0}) (sY : Y ⟶ Spec (CommRingCat.of k)) (f : Y ⟶ X),
        IsIntegral Y ∧ Smooth sY ∧ IsProper sY ∧ f ≫ sX = sY ∧
          IsBirationalMorphism f
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English claim matches Result. Result asks for an integral Y that is smooth and proper over k, and a k-morphism Y → X (f ≫ sX = sY) that is an isomorphism over a nonempty open set. That is what "smooth complete birational model" means. The English does not claim that f itself is proper, and Result doesn't state it either, so nothing is overclaimed. The side remarks are accurate: the problem is known up to dimension 3 by Abhyankar and Cossart–Piltant and is open from dimension 4.
- **From wild: no.** Result is a special case of Hypothesis with one easy step added. You restrict Hypothesis to the case where X → Spec k is proper. A proper map is already separated, locally of finite type and quasi-compact, so X meets the hypothesis's definition of a variety. Then you compose the proper maps f and sX to get that sY is proper. This is a weakening of the open conjecture, not a new consequence of it. The whole non-trivial content (a smooth, birational model) is copied straight from Hypothesis. The writeup admits this itself: "the only other ingredient is that proper morphisms compose." Result is still open, but that is because it is a weak form of the open problem, not because Hypothesis does any real work. Since special cases and restatements count as NO, the answer is NO.
- **Novelty: known.** "Every complete variety has a smooth complete birational model" is the standard weak (birational) form of resolution of singularities. It has long been stated as the open problem in characteristic p for dimension at least 4. There is nothing new here.
- **Searches.** One search: "resolution of singularities positive characteristic smooth complete birational model dimension 4 open Cossart Piltant". It confirmed that threefolds are done by Cossart–Piltant and that dimension 4 and up is still open. Wikipedia gives this status as of 2019. I found no source on the smooth-complete-model version in dimension 4, so newer work could exist that the search missed. Sources:
  - [Cossart–Piltant, arXiv 1412.0868](https://arxiv.org/pdf/1412.0868)
  - [Wikipedia: Local uniformization](https://en.wikipedia.org/wiki/Local_uniformization)
  - [Cutkosky, arXiv math/0606530](https://arxiv.org/pdf/math/0606530)
  - [Piltant, Singularities 2010 slides](https://lmv.math.cnrs.fr/wp-content/uploads/2011/06/pdf_sing2010_piltant.pdf)
  - [Wikipedia: Resolution of singularities](https://en.wikipedia.org/wiki/Resolution_of_singularities)
- **Verdict.** Not worth keeping. It is a trivial special case of the hypothesis.
