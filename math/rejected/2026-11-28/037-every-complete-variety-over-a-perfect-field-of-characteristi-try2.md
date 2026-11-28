# Every complete variety over a perfect field of characteristic p is birational to a smooth complete variety

- Hypothesis: #37 Resolution of singularities in characteristic p ([file](../../hypotheses/037-resolution-of-singularities-in-characteristic-p.md), [Lean](../../formal/H037.lean))
- Date: 2026-11-28
- Status: REJECTED
- Lean: [037-every-complete-variety-over-a-perfect-field-of-characteristi-try2.lean](037-every-complete-variety-over-a-perfect-field-of-characteristi-try2.lean)

## Result
Let k be a perfect field of characteristic p > 0. Let X be a complete variety over k, meaning an integral scheme that is proper over k. Then there is a smooth integral k-scheme Y that is also proper over k, and Y is birational to X over k. Concretely, there are nonempty opens V ⊆ Y and U ⊆ X and an isomorphism V ≅ U of k-schemes.

Every complete variety over such a field therefore has a smooth complete birational model. Many birational invariants are defined only through such a model. Examples are the plurigenera, the Kodaira dimension, and h^0 of the sheaves of differential forms. For dimension 4 and above in characteristic p, nobody knows whether these models exist. Without the wild claim, a smooth complete model is not available. Compactifying a smooth open part of X brings the singularities back at infinity, and de Jong's alterations are only generically finite, not birational.

## How it follows from the hypothesis
1. Let X be a complete variety over k. Being proper over k, X is separated and of finite type over k, so the Hypothesis applies to it. It gives a smooth integral Y, a structure map sY, and a proper map f : Y → X with f ≫ sX = sY. It also gives a nonempty open U ⊆ X such that f restricts to an isomorphism f⁻¹(U) → U.
2. sY = f ≫ sX is a composite of two proper morphisms, so sY is proper. This means Y is complete.
3. Set V = f⁻¹(U) and let e be the isomorphism V ≅ U from step 1, namely the restriction of f.
4. e is compatible with the k-structures. The identity (f|_U) ≫ ι_U = ι_V ≫ f, together with f ≫ sX = sY, gives e ≫ ι_U ≫ sX = ι_V ≫ sY.

## Why the hypothesis is needed
In dimension at most 3, resolution is known by the work of Abhyankar and Cossart–Piltant. In dimension 4 and above, nobody knows whether every complete variety over a perfect field of characteristic p is birational to a smooth complete variety. The Result implies resolution for complete varieties up to birational equivalence. That is exactly the open part of the problem, and the known tools do not give it:
- Generic smoothness gives a smooth open piece of X, but that piece is not complete.
- Nagata compactification gives a complete piece, but it may not be smooth.
- De Jong's alterations are smooth and complete, but they are not birational to X.

The only input that makes Y both smooth and complete while staying birational to X is a proper birational map from a smooth scheme, which is what the Hypothesis provides.

```lean
open AlgebraicGeometry CategoryTheory

/-- Every complete variety over a perfect field of characteristic `p` is
birational over `k` to a smooth complete variety: there is a smooth, proper,
integral `k`-scheme `Y`, nonempty opens `V ⊆ Y` and `U ⊆ X`, and a
`k`-isomorphism `V ≅ U`. -/
def Result : Prop :=
  ∀ (k : Type) [Field k] [PerfectField k] (p : ℕ), p.Prime → CharP k p →
    ∀ (X : Scheme.{0}) (sX : X ⟶ Spec (CommRingCat.of k)),
      IsIntegral X → LocallyOfFiniteType sX → QuasiCompact sX → IsProper sX →
      ∃ (Y : Scheme.{0}) (sY : Y ⟶ Spec (CommRingCat.of k)),
        IsIntegral Y ∧ Smooth sY ∧ IsProper sY ∧
        ∃ (V : Y.Opens) (U : X.Opens), (U : Set X).Nonempty ∧
          ∃ e : V.toScheme ≅ U.toScheme, e.hom ≫ U.ι ≫ sX = V.ι ≫ sY
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**Match.** The English and the Lean Result say the same thing. Both cover integral X that is proper over a perfect field k of characteristic p. Both conclude that there is an integral Y that is smooth and proper over k, with a nonempty open U ⊆ X and a k-compatible isomorphism V ≅ U. The Lean code doesn't state that V is nonempty, but that follows from U being nonempty and the isomorphism. The extra English text is background, such as the dimension ≤ 3 cases (Abhyankar, Cossart–Piltant) and the remarks on de Jong alterations and Nagata compactification. It doesn't add anything to the claim. The universe restriction `Scheme.{0}` doesn't matter here.

**From the wild part.** The Result is a special case of the Hypothesis, slightly weakened, and the derivation is trivial:
1. Restrict the Hypothesis to proper X.
2. A composite of proper maps is proper, so Y is proper over k.
3. Set V = f⁻¹(U).

So the Hypothesis is applied once, directly, and nothing is built on it. The Result is the "birational" or "weak" form of resolution, meaning a smooth complete model up to birational equivalence. Weak resolution for projective varieties is a standard, well-known corollary of resolution. In characteristic p it is open in its own right, but that only means the Result is still unproven. It doesn't mean it is a new consequence of the Hypothesis. By the rule against restatements and special cases, the answer is NO.

**Novelty.** It is well known that full resolution implies a smooth projective (or complete) birational model. That existence question is itself a standard open problem in positive characteristic, open in dimension ≥ 4. For example, Cutkosky's paper (arXiv math/0606530) lists the existence of a smooth projective birational model as open in characteristic p. Local uniformization in dimension ≥ 4 is also listed as open. Nothing here is new.

**Searches.** I ran one query: "existence of smooth projective birational model positive characteristic dimension 4 open problem resolution of singularities".

Sources:
- [arXiv math/0606530 (Cutkosky)](https://arxiv.org/abs/math/0606530)
- [Local uniformization – Wikipedia](https://en.wikipedia.org/wiki/Local_uniformization)
- [arXiv 2602.06553](https://arxiv.org/html/2602.06553v1)
- [arXiv 2506.15491](https://www.arxiv.org/pdf/2506.15491)
- [arXiv 1802.05010](https://arxiv.org/pdf/1802.05010)
