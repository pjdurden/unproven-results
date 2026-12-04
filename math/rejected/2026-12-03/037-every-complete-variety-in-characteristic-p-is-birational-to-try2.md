# Every complete variety in characteristic p is birational to a smooth complete variety

- Hypothesis: #37 Resolution of singularities in characteristic p ([file](../../hypotheses/037-resolution-of-singularities-in-characteristic-p.md), [Lean](../../formal/H037.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [037-every-complete-variety-in-characteristic-p-is-birational-to-try2.lean](037-every-complete-variety-in-characteristic-p-is-birational-to-try2.lean)

## Result
Let k be a perfect field of characteristic p > 0 and let X be a proper variety over k (integral, and proper over Spec k). Then there is a smooth, proper, integral k-scheme Y that is birational to X over k. That is, Y has a nonempty open V and X has a nonempty open U, and there is a k-isomorphism V ≅ U.

So every function field of a complete variety in characteristic p has a smooth complete model. This is known up to dimension 3. In dimension 4 and higher, in positive characteristic, it is open, because no construction of smooth complete models is known there.

## How it follows from the hypothesis
1. X is proper over k. That makes it of finite type, quasi-compact and separated, so it is a variety in the sense of the Hypothesis. The Hypothesis then gives a smooth integral Y, a proper k-morphism f : Y → X, and a nonempty open U ⊆ X such that the restriction f⁻¹(U) → U is an isomorphism.
2. Y → Spec k is the composite of the proper map f with the proper map X → Spec k. A composite of proper maps is proper, so Y is complete.
3. Take V = f⁻¹(U). Write U as the image of its inclusion U → X and pick a point u of U. The inverse of the restricted isomorphism sends u to a point of V. So V is nonempty.
4. The isomorphism is f restricted to U, and it is compatible with the structure maps to Spec k. Composing with U → X → Spec k gives V → Y → X → Spec k, which equals V → Y → Spec k because f followed by the structure map of X is the structure map of Y.

## Why the hypothesis is needed
Without the Hypothesis, what is known unconditionally is weaker in each direction:
- Generic smoothness gives a smooth open piece of X, but that piece is not complete.
- Alterations give a smooth complete Y, but the map Y → X is only generically finite, not birational.
- Resolution results are known only in dimension at most 3.

Getting a model that is smooth, complete and birational to X all at once, in every dimension, is exactly what the open resolution claim provides. Step 2 depends on the resolution map being proper, and steps 3 and 4 depend on it being birational.

```lean
open AlgebraicGeometry CategoryTheory

/-- Every proper variety over a perfect field of characteristic `p > 0` is
birational over `k` to a smooth, proper, integral `k`-scheme: nonempty opens
`U ⊆ X` and `V ⊆ Y` are isomorphic compatibly with the maps to `Spec k`. -/
def Result : Prop :=
  ∀ (k : Type) [Field k] [PerfectField k] (p : ℕ), p.Prime → CharP k p →
    ∀ (X : Scheme.{0}) (sX : X ⟶ Spec (CommRingCat.of k)),
      IsIntegral X → IsProper sX →
      ∃ (Y : Scheme.{0}) (sY : Y ⟶ Spec (CommRingCat.of k)),
        IsIntegral Y ∧ Smooth sY ∧ IsProper sY ∧
          ∃ (U : X.Opens) (V : Y.Opens), (U : Set X).Nonempty ∧ (V : Set Y).Nonempty ∧
            ∃ e : (V : Scheme) ≅ (U : Scheme), e.hom ≫ U.ι ≫ sX = V.ι ≫ sY
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: **Match.** The English claim says what the Lean `Result` says. The objects agree: k is a perfect field of characteristic p, X is integral and proper over Spec k, and Y is integral, smooth and proper over k. Birationality agrees too: there are nonempty opens U ⊆ X and V ⊆ Y with an isomorphism V ≅ U, and `e.hom ≫ U.ι ≫ sX = V.ι ≫ sY` makes that isomorphism respect the maps to Spec k. "Known up to dimension 3" is just commentary and doesn't make the claim any stronger.

**From the wild part.** No. `Result` is a weakened special case of the Hypothesis, obtained in a few trivial steps:
- Restrict the Hypothesis to proper X. Proper already gives finite type and separated.
- Composing two proper maps gives a proper map, so Y is proper over k.
- Take V = f⁻¹(U).

Nothing beyond the Hypothesis itself does any work. The resolution claim provides all the content, and the proof only throws information away. It forgets the morphism Y → X and keeps only a birational equivalence. `Result` is still an open statement in dimension 4 and up. But it is a well-known weaker corollary of resolution, sometimes phrased as "existence of smooth complete models of function fields". That makes it the textbook consequence of the conjecture, so the derivation adds nothing.

**Novelty.** "Every function field in characteristic p has a smooth projective/complete model" is a standard, long-recognised open problem. It is known to follow from resolution of singularities, and it is related to local uniformization. One search surfaced the following:
- Schwede's lecture notes say resolution in characteristic p is not known in dimension ≥ 4.
- Wikipedia's local uniformization article says local uniformization in positive characteristic for dimension ≥ 4 was open as of 2019.
- de Jong's alterations give only a generically finite map, not a birational one.
- Yi Hu's arXiv:2203.03842 claims full resolution over perfect fields. I found no sign that it has been refereed or accepted.

Verdict: not worth keeping. It is a trivial weakening of the hypothesis and a known consequence of it, not a new result.

Sources:
- [Yi Hu, arXiv:2203.03842](https://arxiv.org/pdf/2203.03842)
- [Local uniformization (Wikipedia)](https://en.wikipedia.org/wiki/Local_uniformization)
- [Weak Hironaka theorem, alg-geom/9603019](https://arxiv.org/pdf/alg-geom/9603019)
- [Algebraic surfaces in positive characteristic, arXiv:0912.4291](https://arxiv.org/pdf/0912.4291)
- [SLMath lecture notes](https://legacy.slmath.org/workshops/862/schedules/25966/documents/50201/assets/85736)
