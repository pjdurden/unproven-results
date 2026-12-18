# Varieties of general type over number fields are not dominated by varieties with dense rational points

- Hypothesis: #11 Bombieri-Lang conjecture ([file](../../hypotheses/011-bombieri-lang-conjecture.md), [Lean](../../formal/H011.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [011-varieties-of-general-type-over-number-fields-are-not-dominat-try1.lean](011-varieties-of-general-type-over-number-fields-are-not-dominat-try1.lean)

## Result
Let K be a number field and X a smooth, proper, integral K-scheme of general type. Let Y be any K-scheme whose K-rational points are Zariski dense. Then no K-morphism Y → X has Zariski-dense image.

Y needs no smoothness, properness, integrality or finiteness condition. So a variety of general type over a number field is never the dominant image of something with dense rational points: not of a unirational variety, not of a group variety with dense points, not of a cover with dense points, and so on.

## How it follows from the hypothesis
1. Suppose φ : Y → X is a K-morphism, meaning φ ≫ f = g, with dense image, and suppose the K-points of Y are dense.
2. A K-point of Y is a section s with s ≫ g = 1. Then s ≫ φ is a section of f, because (s ≫ φ) ≫ f = s ≫ (φ ≫ f) = s ≫ g = 1. Its image point is φ(s(p)). So φ sends rational points of Y to rational points of X.
3. φ is continuous and has dense range, and the rational points of Y are dense. So the image under φ of the rational points of Y is dense in X (`DenseRange.dense_image`).
4. That image lies inside the rational points of X (step 2), so the rational points of X are dense (`Dense.mono`).
5. This contradicts the hypothesis applied to X.

The converse also holds: take Y = X and φ = identity. So the Result is equivalent to the hypothesis.

## Why the hypothesis is needed
Taking Y = X and φ = 1 in the Result gives back the full hypothesis. Proving the Result without it would therefore prove the Bombieri-Lang conjecture as formalized here, which is open. The `reverse` theorem below proves this step formally.

```lean
open AlgebraicGeometry CategoryTheory

/-- A smooth proper integral variety of general type over a number field is never the dominant
image of a `K`-scheme whose `K`-rational points are Zariski dense. -/
def Result : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Scheme.{0}) [AlgebraicGeometry.IsIntegral X]
    (f : X ⟶ Spec (CommRingCat.of K)),
    AlgebraicGeometry.Smooth f → AlgebraicGeometry.IsProper f → IsGeneralType f →
    ∀ (Y : Scheme.{0}) (g : Y ⟶ Spec (CommRingCat.of K)) (φ : Y ⟶ X), φ ≫ f = g →
      Dense (rationalPoints g) → ¬ Dense (Set.range (fun y : Y => φ y))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English statement says what Result says and no more. Y is an arbitrary K-scheme with no conditions, a K-morphism is encoded as φ ≫ f = g, and "dense image" is `Dense (Set.range φ)`. X has the same hypotheses as in the Hypothesis: smooth, proper, integral, and of general type in the custom `IsGeneralType` sense. One unflagged gap: the English says "positive dimensional", but that isn't in Result's statement. It is hidden inside the custom `IsGeneralType` definition (via 0 < d), so it matches but you can't see it from the signature.
- **From wild: NO.** Result is equivalent to the Hypothesis. Setting Y = X and φ = identity gives the Hypothesis back, and the submission says so and proves it in its `reverse` theorem. The forward direction is general topology only: K-points of Y map to K-points of X, and the image of a dense set under a continuous map with dense range is dense. No algebraic geometry is used. The Hypothesis is applied once, directly to X, so Result is a restatement in a different wrapper. That is the "restatement or special case" exclusion.
- **Novelty: KNOWN, as folklore.** "Under Bombieri–Lang, a variety of general type can't be dominated by a variety with dense rational points" is the standard one-line consequence. It is the usual reason unirational or rationally connected varieties, and abelian varieties with dense points, are treated as the opposite of general type, as in Campana's "special" varieties and Hassett–Tschinkel's work on potential density. My one search found no source stating this exact sentence, but the argument is routine and adds no content beyond the Hypothesis.
- **Side note, not verified.** One source claims Alpöge announced a proof of Vojta's conjecture, and with it Bombieri–Lang, on 7 Dec 2026. If that holds up, the Hypothesis is no longer an open "wild" assumption, which weakens the case for keeping this even more.
- **Verdict: discard.** It is the Hypothesis plus Dense.mono, with nothing added.

Sources:
- [Wikipedia: Bombieri–Lang conjecture](https://en.wikipedia.org/wiki/Bombieri%E2%80%93Lang_conjecture)
- [MathWorld: Bombieri–Lang Conjecture](https://mathworld.wolfram.com/Bombieri-LangConjecture.html)
- [MathWorld: Weak Bombieri–Lang Conjecture](https://mathworld.wolfram.com/WeakBombieri-LangConjecture.html)
- [arXiv 2012.15765: On the Bombieri–Lang Conjecture over finitely generated fields](https://www.arxiv.org/abs/2012.15765)
- [arXiv 1407.7750: Invitation to integral and rational points on curves and surfaces](https://arxiv.org/pdf/1407.7750)
- [arXiv 2611.30644: On the work of Jacob Tsimerman (source of the Alpöge mention)](https://arxiv.org/pdf/2611.30644)
