# Under Bombieri-Lang, nothing that dominates a variety of general type has Zariski dense rational points

- Hypothesis: #11 Bombieri-Lang conjecture ([file](../../hypotheses/011-bombieri-lang-conjecture.md), [Lean](../../formal/H011.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [011-under-bombieri-lang-nothing-that-dominates-a-variety-of-gene-try2.lean](011-under-bombieri-lang-nothing-that-dominates-a-variety-of-gene-try2.lean)

## Result
Let K be a number field and let X be a smooth, proper, integral K-scheme of general type. Let Y be any K-scheme and g : Y → X any dominant K-morphism. Then the K-rational points of Y are not Zariski dense in Y.

There are no conditions on Y: it need not be smooth, proper, integral or of general type. Any covering, any fibration over X, or any product X × Z with its projection to X therefore has a non-dense set of K-points. In particular, a variety whose K-points are dense (for example a K-unirational one) cannot dominate a variety of general type over K. Taking Y = X and g = id gives back the hypothesis, so the Result is a strict generalisation of Bombieri-Lang and is equivalent to it.

## How it follows from the hypothesis
1. Suppose the K-points of Y were dense in Y. We will show that the K-points of X are then dense in X, which contradicts the hypothesis.
2. Take a K-point s : Spec K → Y of Y with s ≫ f_Y = id. Then s ≫ g is a K-point of X, because (s ≫ g) ≫ f = s ≫ (g ≫ f) = s ≫ f_Y = id. Its image point is g(s(p)). So g maps the set Y(K) into X(K).
3. g is continuous and has dense image. A continuous map with dense range sends dense sets to dense sets, so g(Y(K)) is dense in X.
4. Since g(Y(K)) ⊆ X(K), the set X(K) is dense in X. This contradicts Bombieri-Lang for X.
5. Converse: apply the Result with Y = X, f_Y = f and g = 𝟙. The identity map has dense range, so the hypothesis comes back.

## Why the hypothesis is needed
The Result applied to Y = X, g = id is exactly the statement that X(K) is not dense for every smooth proper variety X of general type over a number field. That is the open Bombieri-Lang conjecture. So the Result is equivalent to the hypothesis (see `reverse`) and cannot be proved without it. The extra content is the transfer step: K-points move forward along K-morphisms, and dominant maps preserve density. This step is what makes the non-density spread from X to every K-scheme that dominates it.

```lean
open AlgebraicGeometry CategoryTheory

/-- Under Bombieri-Lang: any `K`-scheme `Y` admitting a dominant `K`-morphism to a smooth proper
variety of general type over a number field `K` has non-dense `K`-rational points. -/
def Result : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Scheme.{0}) [AlgebraicGeometry.IsIntegral X]
    (f : X ⟶ Spec (CommRingCat.of K)),
    AlgebraicGeometry.Smooth f → AlgebraicGeometry.IsProper f → IsGeneralType f →
      ∀ (Y : Scheme.{0}) (fY : Y ⟶ Spec (CommRingCat.of K)) (g : Y ⟶ X),
        g ≫ f = fY → DenseRange (fun y : Y => g y) → ¬ Dense (rationalPoints fY)
```

## Check report (separate AI call)
**MATCH:** YES

**FROM_WILD:** NO

**NOVELTY:** KNOWN

**NOTES:**

**1. MATCH**
- The English claim matches the Lean `Result`.
  - "Dominant" is modelled as `DenseRange` of the map on points.
  - "K-morphism" is the condition `g ≫ f = fY`.
  - The conclusion is that `rationalPoints fY` is not dense.
  - `Y` really has no other conditions, as the English says.
- One wording fault: the English calls the Result both a "strict generalisation" of the hypothesis and "equivalent" to it. Logically it is equivalent. The extra generality is only the trivial transfer step below.
- `IsGeneralType` is a custom definition, and the hypothesis and the Result both use it in the same way. So any problems with that definition affect both sides equally and don't cause a mismatch.

**2. FROM_WILD**
- The hypothesis is used, but the only new content is two trivial steps:
  - A K-point of Y, pushed forward along g, gives a K-point of X.
  - A continuous map with dense image sends dense sets to dense sets.
- Taking Y = X and g = id gives back the hypothesis exactly. So the Result is the hypothesis with a few lines of topology attached.
- The task says to answer NO for restatements. This one is equivalent to the hypothesis with a trivial wrapper, so the answer is NO.

**3. NOVELTY**
- This is a standard, textbook consequence of the weak Lang conjecture. Varieties that admit a dominant map to a variety of general type are called "Lang varieties" (as in Abramovich's survey), and non-density of their rational points is noted there as an immediate consequence.
- Abramovich, "Birational geometry for number theorists," states it directly: if there is a dominant rational map X → Z with Z a positive-dimensional variety of general type, then X(k) is not Zariski dense. The Result here is slightly weaker, since it uses a morphism rather than a rational map.
- Caporaso–Harris–Mazur and Abramovich–Voloch also use the related idea of Lang maps.
- Search used: "Bombieri-Lang conjecture dominant map to variety of general type rational points not dense unirational".

**Verdict:** not worth keeping. It is a trivial reformulation of a known corollary.

Sources:
- [Abramovich, Birational geometry for number theorists (math/0701105)](https://arxiv.org/pdf/math/0701105)
- [Lang maps and Harris's conjecture (alg-geom/9512015)](https://arxiv.org/pdf/alg-geom/9512015)
- [Lang's conjectures, Conjecture H, and uniformity (alg-geom/9505020)](https://arxiv.org/pdf/alg-geom/9505020)
- [Bombieri–Lang conjecture, Wikipedia](https://en.wikipedia.org/wiki/Bombieri%E2%80%93Lang_conjecture)
