# Under Bombieri-Lang, a scheme with Zariski-dense rational points has no dominant map to a variety of general type

- Hypothesis: #11 Bombieri-Lang conjecture ([file](../../hypotheses/011-bombieri-lang-conjecture.md), [Lean](../../formal/H011.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [011-under-bombieri-lang-a-scheme-with-zariski-dense-rational-poi-try2.lean](011-under-bombieri-lang-a-scheme-with-zariski-dense-rational-poi-try2.lean)

## Result
Let K be a number field and X a smooth, proper, integral K-scheme of general type. Let Y be any K-scheme whose K-rational points are Zariski dense. Y need not be integral, smooth, proper or of finite type. Then no K-morphism g : Y → X is dominant: the image g(Y) is never Zariski dense in X.

So, assuming Bombieri-Lang, having dense rational points rules out dominating a variety of general type. Unconditionally, this kind of dominance obstruction is known only in special cases, for example when X is a curve (by Faltings). In higher dimension it is open.

## How it follows from the hypothesis
1. Suppose instead that Y(K) is dense in Y and that g has dense image in X. Note that the structure map of Y is g followed by f.
2. A morphism of schemes is continuous on points. A continuous map with dense range sends dense sets to dense sets. So g(Y(K)) is dense in X.
3. Take a rational point y = s(p) of Y, where s : Spec K → Y satisfies s ≫ g ≫ f = 𝟙. Then s ≫ g is a section of f, and its image point is g(y). So g(Y(K)) ⊆ X(K).
4. A set containing a dense set is dense, so X(K) is dense in X.
5. Bombieri-Lang says X(K) is not dense, because X is smooth, proper and of general type over a number field. This contradicts step 4.

## Why the hypothesis is needed
Y is arbitrary, so the statement does not depend on any geometry of Y. The only thing that stops dense rational points from pushing forward to dense rational points on X is the Bombieri-Lang non-density of X(K). Without it, nothing prevents a variety with dense rational points from mapping dominantly onto a variety of general type. Ruling this out in dimension two or more is an open arithmetic problem, related to Campana's conjectures on special varieties. Topology and functoriality only move density from Y to X. The contradiction itself comes entirely from the hypothesis.

```lean
open AlgebraicGeometry CategoryTheory

/-- Over a number field, if `X` is smooth, proper, integral and of general type, then no
`K`-scheme `Y` with Zariski-dense rational points maps dominantly to `X`. -/
def Result : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Scheme.{0}) [AlgebraicGeometry.IsIntegral X]
    (f : X ⟶ Spec (CommRingCat.of K)),
    AlgebraicGeometry.Smooth f → AlgebraicGeometry.IsProper f → IsGeneralType f →
      ∀ (Y : Scheme.{0}) (g : Y ⟶ X),
        Dense (rationalPoints (g ≫ f)) → ¬ DenseRange (⇑g)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match:** The English matches the Lean `Result`. Y is any K-scheme (no integrality, finiteness or properness required). Its K-points are taken through the structure map g ≫ f. The conclusion is that g has no dense range. The remarks that only the curve case is known unconditionally (via Faltings) and that the higher-dimensional case is open are commentary, not part of the claim.
- **From wild:** No. The result is the hypothesis plus one line of topology: a dominant map pushes dense K-points forward to dense K-points. Setting Y = X and g = id gives Bombieri-Lang back exactly, so Result and Hypothesis are equivalent. The hypothesis is used once, after a trivial reduction. The section "Why the hypothesis is needed" oversells this: there is no new idea beyond pushing density forward. The real open problem is Bombieri-Lang itself, not this corollary.
- **Novelty:** This is a standard, well-known remark. It is the usual "simple consequence" of Lang's conjecture: a variety that dominates a positive-dimensional variety of general type has non-dense rational points. It is also the starting point of Harris's notion of "Lang dimension", and it is stated in Abramovich's 1995 papers and in Campana-style surveys on special varieties.
- **Search:** "Lang conjecture implies variety with dense rational points cannot dominate variety of general type". Relevant hits:
  - [Abramovich, alg-geom/9507015](https://arxiv.org/abs/alg-geom/9507015)
  - [alg-geom/9512015](https://arxiv.org/pdf/alg-geom/9512015)
  - [Birational geometry for number theorists, math/0701105](https://arxiv.org/pdf/math/0701105)
  - [Nonspecial varieties and Generalized Lang-Vojta conjectures, 2001.10229](https://arxiv.org/pdf/2001.10229)
  - [Arithmetic and geometry of Kobayashi hyperbolicity, math/0412102](https://arxiv.org/pdf/math/0412102)
- **Verdict:** Not worth keeping. It restates the hypothesis and is already known.
