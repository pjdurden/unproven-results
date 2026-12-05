# Every proper variety over a perfect field of characteristic p has a smooth proper birational model

- Hypothesis: #37 Resolution of singularities in characteristic p ([file](../../hypotheses/037-resolution-of-singularities-in-characteristic-p.md), [Lean](../../formal/H037.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [037-every-proper-variety-over-a-perfect-field-of-characteristic-try2.lean](037-every-proper-variety-over-a-perfect-field-of-characteristic-try2.lean)

## Result
Let k be a perfect field of characteristic p > 0. Let X be an integral scheme that is proper over k, meaning separated, of finite type and universally closed. Then there is an integral scheme Y that is both smooth and proper over k, together with:
- a nonempty open U of X,
- an open V of Y,
- an isomorphism of k-schemes U ≅ V.

So X and Y are birational over k, and every complete variety in characteristic p has a smooth complete birational model.

## How it follows from the hypothesis
1. Apply the hypothesis to X. This gives a smooth integral k-scheme Y, a proper k-morphism f : Y → X with f followed by sX equal to sY, and a nonempty open U of X over which f restricts to an isomorphism f⁻¹(U) → U.
2. The four conditions on sX (separated, universally closed, of finite type, quasi-compact) combine into the statement that sX is proper.
3. Proper morphisms are closed under composition. So sY = f ≫ sX is proper. This is the step that uses properness of the resolution: with a merely birational f, Y would not be complete.
4. Set V = f⁻¹(U) and take e to be the inverse of the isomorphism f restricted to f⁻¹(U).
5. Over k, check that e followed by V → Y → Spec k equals U → X → Spec k. Restriction commutes with the inclusions: (f restricted to U) ≫ (U → X) = (V → Y) ≫ f. Rewrite with this identity and cancel the inverse against the isomorphism.

## Why the hypothesis is needed
Whether every complete variety in characteristic p has a smooth complete birational model is open in dimension 4 and higher. It is known in dimension at most 3 by work of Abhyankar and of Cossart and Piltant.

The known substitutes do not give it:
- Generic smoothness only gives a smooth open piece, which is not complete.
- de Jong's alterations give a smooth proper Y with a generically finite map to X, which is not birational.

The argument needs both parts of the hypothesis. Properness of the resolution f is what makes Y complete. Birationality, carried along by the isomorphism of opens, is what makes Y a model of X rather than a cover of it. If either part is weakened to what is currently known, the result no longer follows.

```lean
open AlgebraicGeometry CategoryTheory

/-- Every proper integral scheme over a perfect field of positive characteristic
is birational, over `k`, to a smooth proper integral `k`-scheme: there are a
nonempty open `U ⊆ X`, an open `V ⊆ Y`, and a `k`-isomorphism `U ≅ V`. -/
def Result : Prop :=
  ∀ (k : Type) [Field k] [PerfectField k] (p : ℕ), p.Prime → CharP k p →
    ∀ (X : Scheme.{0}) (sX : X ⟶ Spec (CommRingCat.of k)),
      IsIntegral X → LocallyOfFiniteType sX → QuasiCompact sX → IsSeparated sX →
      UniversallyClosed sX →
      ∃ (Y : Scheme.{0}) (sY : Y ⟶ Spec (CommRingCat.of k)),
        IsIntegral Y ∧ Smooth sY ∧ IsProper sY ∧
        ∃ (U : X.Opens) (V : Y.Opens) (e : U.toScheme ≅ V.toScheme),
          (U : Set X).Nonempty ∧ e.hom ≫ V.ι ≫ sY = U.ι ≫ sX
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match:** The English claim states what Result says and no more. X is integral, and separated + finite type + universally closed is exactly what proper means. Y is integral, smooth and proper over k. There is a nonempty open U ⊆ X, an open V ⊆ Y, and an isomorphism U ≅ V that is compatible with the maps to Spec k. The surrounding statements are also correct: the problem is open in dimension ≥ 4 and known in dimension ≤ 3 (Abhyankar; Cossart–Piltant). Neither generic smoothness nor de Jong's alterations give this result.
- **From_wild, answered NO:** The hypothesis is the wild part, but Result only uses it in a trivial way. You restrict the hypothesis to proper X, then use that a composition of proper maps is proper (sY = f ≫ sX). The birational isomorphism is just the inverse of f over U. Result is weaker than the hypothesis and gets no new mathematics out of it. It has the same open status as the hypothesis: its truth depends entirely on the hypothesis and is not proved by anything else. Every textbook treats "every complete variety has a smooth complete birational model" as an immediate corollary of resolution. In short, this is a special case of the hypothesis and nothing more.
- **Novelty:** The statement that a smooth proper or projective birational model exists in characteristic p is well known. People describe it as a standard consequence of resolution and as a famous open problem in its own right. For example, Kodaira dimension in characteristic p can only be defined in the usual way when such a model exists (Patakfalvi). The deduction from resolution is folklore.
- **Verdict:** Not worth keeping. It is a correct but trivial special case of the hypothesis.
- **Searches:** I ran one query: "existence of smooth proper birational model positive characteristic open problem dimension 4 resolution of singularities consequence". Sources:
  - [Wikipedia: Resolution of singularities](https://en.wikipedia.org/wiki/Resolution_of_singularities)
  - [Patakfalvi, Semi-positivity in positive characteristics](https://arxiv.org/pdf/1208.5391)
  - [Adventures in algebraic geometry](https://arxiv.org/pdf/2407.10041)
  - [Wikipedia: Local uniformization](https://en.wikipedia.org/wiki/Local_uniformization)
  - [Hacon–Witaszek, relative MMP for fourfolds](https://resolve.cambridge.org/core/services/aop-cambridge-core/content/view/C2E369C389C6A7DFAD5F8FDEBE6AC4D1/S2050508623000069a.pdf/on-the-relative-minimal-model-program-for-fourfolds-in-positive-and-mixed-characteristic.pdf)
