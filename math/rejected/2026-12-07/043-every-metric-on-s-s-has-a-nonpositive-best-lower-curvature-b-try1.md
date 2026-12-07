# Every metric on S² × S² has a nonpositive best lower curvature bound

- Hypothesis: #43 S2 x S2 has no positive curvature ([file](../../hypotheses/043-s2-x-s2-has-no-positive-curvature.md), [Lean](../../formal/H043.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [043-every-metric-on-s-s-has-a-nonpositive-best-lower-curvature-b-try1.lean](043-every-metric-on-s-s-has-a-nonpositive-best-lower-curvature-b-try1.lean)

## Result
Take any smooth Riemannian metric g on S² × S², and suppose a real number κ is a lower bound for its sectional curvature everywhere. That means at every point p, for every pair of linearly independent tangent vectors u, v:

⟨R(u,v)v, u⟩ ≥ κ · (g(u,u) g(v,v) − g(u,v)²).

Then κ ≤ 0. Put another way, no smooth metric on S² × S² has sectional curvature bounded below by a positive constant. In particular, no metric on S² × S² satisfies K ≥ 1.

## How it follows from the hypothesis
1. **Strict Cauchy–Schwarz.** Let B be a symmetric, positive definite bilinear form, and let u, v be linearly independent (lemma `gram_pos`). Then B(u,v)² < B(u,u) B(v,v). The steps:
   - u ≠ 0, so a := B(u,u) > 0.
   - Set b := B(u,v) and w := a·v − b·u. By linear independence w ≠ 0, because the coefficient of v is a ≠ 0.
   - Expanding with bilinearity and symmetry gives B(w,w) = a·(a·B(v,v) − b²). Since B(w,w) > 0 and a > 0, the Gram determinant is positive.
2. Suppose, for contradiction, that some smooth metric g has a curvature lower bound κ > 0.
3. At each point p, the lower bound gives the Levi-Civita Christoffel field Γ in the chart at p, smooth on the chart's target. It also gives ⟨R(u,v)v,u⟩ ≥ κ · Gram_g(u,v) at the chart center.
4. Step 1, applied to g p (symmetric and positive definite because g is a metric), shows Gram_g(u,v) > 0 for independent u, v. So κ · Gram > 0, and the sectional curvature at the center is strictly positive.
5. So g is a smooth metric of positive sectional curvature on S² × S². That contradicts the Hopf hypothesis, so κ ≤ 0.

## Why the hypothesis is needed
The Result says that no metric on S² × S² has a uniform positive lower curvature bound. This is the Hopf question in its "pinched from below" form:
- On a compact manifold, a metric with K > 0 has K ≥ δ > 0 for some δ.
- Rescaling then gives K ≥ 1.

So proving the Result outright is as hard as the open conjecture. The only thing that rules out κ > 0 is that S² × S² has no positively curved metric at all. The rest of the argument is the algebra in step 1. That algebra turns the normalized bound into strict positivity on every 2-plane, which is the form the hypothesis can contradict.

```lean
/-- `g` has sectional curvature bounded below by `κ`: in the chart at every point `p`, with
the Levi-Civita Christoffel symbols, `⟨R(u,v)v,u⟩ ≥ κ (|u|²|v|² - ⟨u,v⟩²)` at the center,
for every pair of linearly independent tangent vectors. -/
def HopfCurvBoundedBelow (g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ) (κ : ℝ) : Prop :=
  ∀ p : HopfM, ∃ Γ : HopfV → HopfV →L[ℝ] HopfV →L[ℝ] HopfV,
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Γ (extChartAt HopfI p).target ∧
    HopfIsChristoffel (hopfCoordMetric g p) Γ (extChartAt HopfI p).target ∧
    ∀ u v : HopfV, LinearIndependent ℝ ![u, v] →
      κ * (g p u u * g p v v - g p u v ^ 2) ≤
        hopfCoordMetric g p (extChartAt HopfI p p)
          (hopfCoordCurv Γ (extChartAt HopfI p p) u v v) u

/-- Every smooth metric on `S² × S²` has best lower sectional curvature bound `≤ 0`. -/
def Result : Prop :=
  ∀ g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ, HopfIsSmoothMetric g →
    ∀ κ : ℝ, HopfCurvBoundedBelow g κ → κ ≤ 0
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: Not worth keeping. The Result is a direct weakening of the Hypothesis, not something new that follows from it.

- **MATCH.** The English accurately states what the Lean `Result` says. For every smooth metric g and every κ, if `HopfCurvBoundedBelow g κ` holds then κ ≤ 0. In other words, no metric on S²×S² has sectional curvature ≥ κ > 0. Two small points don't change the verdict. "Best lower bound" is loose wording, since Lean quantifies over every lower bound κ, but that is equivalent. The Gram determinant is computed with `g p` while the curvature uses `hopfCoordMetric g p` at the chart centre; these agree up to the chart-transition derivative at the centre, and the English glosses over that.

- **FROM_WILD.** This is a special case of the Hypothesis. "No metric with K ≥ κ > 0" is weaker than "no metric with K > 0", because K ≥ κ > 0 implies K > 0 on every 2-plane. The only real content in the proof is the strict Cauchy–Schwarz lemma, which says the Gram determinant is positive for independent vectors. That turns the bound κ·Gram into strict positivity, and then the Hypothesis is applied as is. The submission itself says the Result is as hard as the conjecture. On a compact manifold the two statements are equivalent: K > 0 gives K ≥ δ > 0, and rescaling gives K ≥ 1. So the Result is a trivial weakening of the open problem and essentially restates it. The proof contributes nothing about the conjecture itself.

- **NOVELTY.** "S²×S² admits no metric with K ≥ δ > 0" is the standard textbook form of Hopf's product question, and the compactness/rescaling equivalence is folklore. I ran one web search for the Hopf conjecture with S²×S², positive curvature and pinching; nothing new turned up. Related known results: Hsiang–Kleiner showed there is no such metric with an isometric circle action, and Amann–Kennard treat products N×N with torus symmetry (arXiv 1402.7255). One search summary said Brendle and Hung announced in 2026 a metric of positive sectional curvature on S²×S². I could not confirm this from a primary source, so treat it as unverified. If it were true, the Hypothesis would be false. That would make the Result vacuous rather than valuable, so the verdict stands either way.

Sources:
- [Hopf conjecture – Wikipedia](https://www.Wikipedia.org/wiki/Hopf_conjecture)
- [Hopf Conjecture – MathWorld](https://mathworld.wolfram.com/HopfConjecture.html)
- [On a generalized conjecture of Hopf with symmetry (arXiv 1402.7255)](https://arxiv.org/pdf/1402.7255)
- [Positive biorthogonal curvature on S²×S² (arXiv 1210.0043)](https://arxiv.org/pdf/1210.0043)
- [Discrete Hopf (Knill, Harvard)](https://legacy-www.math.harvard.edu/~knill/graphgeometry/papers/discretehopf.pdf)
