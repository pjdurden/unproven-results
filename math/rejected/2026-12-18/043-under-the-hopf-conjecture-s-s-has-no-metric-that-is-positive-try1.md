# Under the Hopf conjecture, S² × S² has no metric that is positively curved in do Carmo's sign convention

- Hypothesis: #43 S2 x S2 has no positive curvature ([file](../../hypotheses/043-s2-x-s2-has-no-positive-curvature.md), [Lean](../../formal/H043.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [043-under-the-hopf-conjecture-s-s-has-no-metric-that-is-positive-try1.lean](043-under-the-hopf-conjecture-s-s-has-no-metric-that-is-positive-try1.lean)

## Result
There is no smooth Riemannian metric on S² × S² that has positive sectional curvature when curvature is written in the convention of do Carmo and Milnor. In that convention R'(u,v)w = ∇_v∇_u w − ∇_u∇_v w and the sectional quantity is ⟨v, R'(u,v)u⟩. The Lean statement spells out R' as its own explicit coordinate formula in the Christoffel symbols, and it pairs the metric with the vectors in the opposite slot order from the frozen statement.

## How it follows from the hypothesis
1. Suppose g is a smooth metric with Christoffel symbols Γ in every chart, and ⟨v, R'(u,v)u⟩ > 0 for every linearly independent pair (u, v) at each chart centre.
2. If (a, b) is linearly independent, then so is (b, a). This is shown with the coefficient criterion `LinearIndependent.pair_iff`.
3. The coordinate metric G = g_q(T·, T·) is symmetric because g is. This lets us swap the arguments: G(x, z) = G(z, x).
4. Unfolding the definitions shows that R'(b,a)b and R(a,b)b are the same coordinate expression. So ⟨R(a,b)b, a⟩ = ⟨a, R'(b,a)b⟩ > 0, which is the positivity required by `HopfPositiveSectional`.
5. So g, with the same Γ in each chart, would be a positively curved metric in the Hypothesis's sense. That contradicts Hypothesis.
6. The same steps run backwards. That gives the converse, so Result is equivalent to Hypothesis.

## Why the hypothesis is needed
Result says that a particular kind of metric does not exist on S² × S², and that is a global statement. Steps 2 to 4 only translate between curvature conventions. They match any such metric with a positively curved metric in the frozen sense, and the converse goes the same way. Proving Result outright would therefore prove Hypothesis, which is the open Hopf conjecture. It is fair to note that Result is Hypothesis rewritten in a different sign convention, not a new consequence. The only work in the derivation is the bookkeeping for the conventions.

```lean
/-- Riemann curvature in coordinates in the do Carmo / Milnor sign convention,
`R'(u,v)w = ∇_v∇_u w − ∇_u∇_v w`, written out explicitly. -/
def hopfCurvDC (Γ : HopfV → HopfV →L[ℝ] HopfV →L[ℝ] HopfV) (y u v w : HopfV) : HopfV :=
  fderiv ℝ Γ y v u w - fderiv ℝ Γ y u v w + Γ y v (Γ y u w) - Γ y u (Γ y v w)

/-- No smooth metric on `S² × S²` has positive sectional curvature `⟨v, R'(u,v)u⟩ > 0`
in the do Carmo convention. -/
def Result : Prop :=
  ¬ ∃ g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ, HopfIsSmoothMetric g ∧
    ∀ p : HopfM, ∃ Γ : HopfV → HopfV →L[ℝ] HopfV →L[ℝ] HopfV,
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Γ (extChartAt HopfI p).target ∧
      HopfIsChristoffel (hopfCoordMetric g p) Γ (extChartAt HopfI p).target ∧
      ∀ u v : HopfV, LinearIndependent ℝ ![u, v] →
        0 < hopfCoordMetric g p (extChartAt HopfI p p) v
              (hopfCurvDC Γ (extChartAt HopfI p p) u v u)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English claim says exactly what Result says. Result states that no smooth metric g on S² × S² has ⟨v, R'(u,v)u⟩ > 0 for every linearly independent (u, v), where R'(u,v)w = ∇_v∇_u w − ∇_u∇_v w is the do Carmo/Milnor convention. I expanded the coordinate formula: `hopfCurvDC Γ y b a b` comes out term for term the same as `hopfCoordCurv Γ y a b b`. Swapping the metric slots uses only the symmetry of g. The English writeup also admits that Result is a restatement, so it does not overclaim.
- **From wild.** It does not really rest on the wild part. Result is the Hypothesis rewritten in a different sign convention with the metric arguments swapped, and the two are logically equivalent; the writeup itself says so in step 6. The only work in the derivation is this bookkeeping:
  - the pair (u, v) is reordered;
  - the inner product's arguments are swapped;
  - the formula is unfolded.

  The open Hopf conjecture is used whole, not to derive anything new. A restatement fails the FROM_WILD test by definition, so it is not worth keeping.
- **Novelty.** The statement is the Hopf conjecture for S² × S² (open, but well known: https://en.wikipedia.org/wiki/Hopf_conjectures). It is a standard fact in Riemannian geometry that sectional curvature doesn't depend on the sign convention: K(σ) is the same number whether you write R as ∇_u∇_v − ∇_v∇_u (with ⟨R(u,v)v,u⟩) or the reverse (with ⟨R(u,v)u,v⟩). I didn't run a web search because nothing here goes beyond the source the prompt cites.
- **Verdict.** Discard. This is a tautological reformulation and adds no mathematical content.
