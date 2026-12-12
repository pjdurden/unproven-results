# Bombieri-Lang extends to every scheme that dominates a variety of general type

- Hypothesis: #11 Bombieri-Lang conjecture ([file](../../hypotheses/011-bombieri-lang-conjecture.md), [Lean](../../formal/H011.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [011-bombieri-lang-extends-to-every-scheme-that-dominates-a-varie-try1.lean](011-bombieri-lang-extends-to-every-scheme-that-dominates-a-varie-try1.lean)

## Result
Let K be a number field and X a smooth, proper, integral K-scheme of general type. Let Y be any K-scheme at all (it need not be integral, smooth, proper or of finite type) with a K-morphism g : Y → X whose image is Zariski dense in X. Then the K-rational points of Y are not Zariski dense in Y.

So the conjecture controls rational points well beyond varieties of general type. It also covers anything that maps dominantly onto one: products with arbitrary schemes, covers, blow-ups, open subschemes and non-reduced thickenings. None of these need to be of general type, smooth or proper.

## How it follows from the hypothesis
1. Fix K, X, the structure map f, the scheme Y and the morphism g with dense image. Give Y the structure map g ≫ f. Suppose, for contradiction, that the rational points of Y are dense.
2. Any K-rational point s : Spec K → Y of Y gives the composite s ≫ g : Spec K → X. Since (s ≫ g) ≫ f = s ≫ (g ≫ f) = id, this composite is a K-rational point of X. So g maps the rational points of Y into the rational points of X.
3. g is continuous on underlying spaces and has dense range. A continuous map with dense range sends dense sets to dense sets. So the image under g of the rational points of Y is dense in X.
4. By step 2 this dense image lies inside the rational points of X, so the rational points of X are dense.
5. This contradicts the hypothesis applied to X.

Conversely, taking Y = X and g = id gives back the hypothesis, so the Result is equivalent to it (`reverse`).

## Why the hypothesis is needed
The only arithmetic input is that the rational points of X are not dense. Everything else is formal topology and composition of morphisms. Without the hypothesis, the case Y = X, g = id of the Result is exactly the open Bombieri-Lang statement. The two directions proved below show that the Result and the hypothesis are equivalent. So the Result cannot be proved without the hypothesis unless the conjecture itself is proved.

```lean
open AlgebraicGeometry CategoryTheory

/-- Any scheme dominating a smooth proper variety of general type over a number field
has non-dense rational points. -/
def Result : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Scheme.{0}) [AlgebraicGeometry.IsIntegral X]
    (f : X ⟶ Spec (CommRingCat.of K)),
    AlgebraicGeometry.Smooth f → AlgebraicGeometry.IsProper f → IsGeneralType f →
      ∀ (Y : Scheme.{0}) (g : Y ⟶ X), Dense (Set.range (fun y : Y => g y)) →
        ¬ Dense (rationalPoints (g ≫ f))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English matches the Lean `Result`. Y is any scheme, and it becomes a K-scheme through `g ≫ f`. The map g only needs a set-theoretically dense image. The conclusion is that the K-points of Y (sections of `g ≫ f`) are not dense in Y. The listed examples (products, covers, blow-ups, open subschemes, thickenings) are just cases of this. They add no new claim, as long as each one really has a dense map to X.
- **FROM_WILD.** This is a restatement of the hypothesis, not a consequence of it. The proof only composes morphisms (a K-point of Y gives a K-point of X) and uses one fact from topology: a continuous map with dense image sends dense sets to dense sets. The author says it is equivalent to the hypothesis (take Y = X and g = id). Being equivalent to the hypothesis is exactly the restatement case that rules for NO. Bombieri–Lang does all the work, and the extension to Y adds no mathematics. Generalising Y to non-integral, non-finite-type or non-reduced schemes is formal and adds nothing arithmetic.
- **NOVELTY.** "If Y maps dominantly onto a variety with non-dense rational points, then Y's rational points are not dense" is a standard one-line remark. It is built into how Lang's conjectures are stated. Varieties that dominate a positive-dimensional general-type variety are called "Lang varieties". The literature notes that weak Lang / Bombieri–Lang immediately gives non-density for them by exactly this argument. Lang's geometric conjecture itself is stated for varieties with a dominant rational map to a general-type variety.
- **Searches.** "dominant rational map rational points dense image dense Bombieri-Lang general type dominates". This turned up Hassett–Tschinkel and related papers on Lang maps, and Abramovich's papers on Lang's conjectures, all using this reduction.
- **Verdict.** Not worth keeping. It's a trivial reformulation that is equivalent to the hypothesis and already standard.

Sources:
- [Lang maps and Harris's conjecture (alg-geom/9512015)](https://arxiv.org/pdf/alg-geom/9512015)
- [ar5iv version](https://ar5iv.labs.arxiv.org/html/alg-geom/9512015)
- [Lang's conjectures, Conjecture H, and uniformity (alg-geom/9505020)](https://arxiv.org/pdf/alg-geom/9505020)
- [Birational geometry for number theorists (math/0701105)](https://arxiv.org/pdf/math/0701105)
- [Recent progress on the geometric Bombieri–Lang conjecture (2607.02165)](https://arxiv.org/pdf/2607.02165)
- [arXiv 2602.02314](https://www.arxiv.org/pdf/2602.02314)
- [Wikipedia: Bombieri–Lang conjecture](https://en.wikipedia.org/wiki/Bombieri%E2%80%93Lang_conjecture)
