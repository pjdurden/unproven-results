# S² × S² has no torsion-free metric connection with positive sectional curvature

- Hypothesis: #43 S2 x S2 has no positive curvature ([file](../../hypotheses/043-s2-x-s2-has-no-positive-curvature.md), [Lean](../../formal/H043.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [043-s-s-has-no-torsion-free-metric-connection-with-positive-sect-try2.lean](043-s-s-has-no-torsion-free-metric-connection-with-positive-sect-try2.lean)

## Result
Take any smooth Riemannian metric g on S² × S². For every point p, look at the metric in the chart centred at p and take any smooth torsion-free connection on that chart that is compatible with the metric. In local terms this means two things. First, Γ(u,w) = Γ(w,u). Second, ∂ₓ G(u,w) = G(Γ(x,u), w) + G(u, Γ(x,w)). The Result says these connections cannot all have strictly positive sectional numerator ⟨R(u,v)v, u⟩ at their chart centres for every linearly independent pair u, v.

The Hypothesis defines curvature through connections that satisfy the Koszul formula. The Result instead uses the defining properties of a torsion-free, metric-compatible connection, so the connections it rules out are described by different conditions.

## How it follows from the hypothesis
1. Symmetry carries over to coordinates. The coordinate metric G = `hopfCoordMetric g p` is (g q)(T·, T·), where T is the derivative of the chart transition. Because g q is symmetric, G y a b = G y b a at every coordinate point y.
2. Compatibility and zero torsion give the Koszul formula. Fix y in the chart and vectors u, w, z. Apply metric compatibility three times:
   - ∂ᵤG(w,z) = G(Γ(u,w),z) + G(w,Γ(u,z))
   - ∂_wG(u,z) = G(Γ(w,u),z) + G(u,Γ(w,z))
   - ∂_zG(u,w) = G(Γ(z,u),w) + G(u,Γ(z,w))

   Zero torsion gives Γ(w,u) = Γ(u,w), Γ(z,u) = Γ(u,z) and Γ(z,w) = Γ(w,z). Symmetry from step 1 gives G(w,Γ(u,z)) = G(Γ(u,z),w). In the expression "first + second − third", the cross terms cancel and what remains is 2·G(Γ(u,w),z). So Γ satisfies `HopfIsChristoffel`.
3. A metric with the property in the Result would therefore satisfy `HopfPositiveSectional` with the same Γ at each point: the smoothness condition and the curvature inequality are unchanged. Such a metric would be a positively curved metric on S² × S², which the Hypothesis rules out.

## Why the hypothesis is needed
The Result asserts that S² × S² carries no smooth metric whose Levi-Civita connection has positive sectional curvature. That is the Hopf question itself; it is not known unconditionally, and nothing in Mathlib comes close to it. The argument above only uses steps 1–3 to turn a connection given by its axioms into one given by the Koszul formula. The Hypothesis then supplies the nonexistence.

The converse also holds in classical geometry, because the Koszul connection of a positive-definite metric is torsion-free and metric-compatible. That direction is not formalized here, since it needs the coordinate metric to be nondegenerate.

```lean
/-- `Γ` is a torsion-free connection compatible with the coordinate metric `G` on `U`:
`Γ(u,w) = Γ(w,u)` and `∂_x G(u,w) = G(Γ(x,u), w) + G(u, Γ(x,w))`. -/
def HopfIsMetricTorsionFree (G : HopfV → HopfV →L[ℝ] HopfV →L[ℝ] ℝ)
    (Γ : HopfV → HopfV →L[ℝ] HopfV →L[ℝ] HopfV) (U : Set HopfV) : Prop :=
  (∀ y ∈ U, ∀ u w : HopfV, Γ y u w = Γ y w u) ∧
  ∀ y ∈ U, ∀ x u w : HopfV,
    fderiv ℝ G y x u w = G y (Γ y x u) w + G y u (Γ y x w)

/-- In the chart at every point, `g` admits a smooth torsion-free metric-compatible
connection with strictly positive sectional numerator `⟨R(u,v)v,u⟩` at the chart centre. -/
def HopfConnPositive (g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ) : Prop :=
  ∀ p : HopfM, ∃ Γ : HopfV → HopfV →L[ℝ] HopfV →L[ℝ] HopfV,
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Γ (extChartAt HopfI p).target ∧
    HopfIsMetricTorsionFree (hopfCoordMetric g p) Γ (extChartAt HopfI p).target ∧
    ∀ u v : HopfV, LinearIndependent ℝ ![u, v] →
      0 < hopfCoordMetric g p (extChartAt HopfI p p)
            (hopfCoordCurv Γ (extChartAt HopfI p p) u v v) u

/-- No smooth metric on `S² × S²` carries torsion-free metric connections of positive
sectional curvature. -/
def Result : Prop :=
  ¬ ∃ g : HopfM → HopfV →L[ℝ] HopfV →L[ℝ] ℝ, HopfIsSmoothMetric g ∧ HopfConnPositive g
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The body of the English text describes `Result` accurately. For every point it takes the chart at that point, a smooth torsion-free metric-compatible Γ, and requires positive ⟨R(u,v)v,u⟩ at the chart centre. The English correctly calls this the Hopf question itself. The heading "S² × S² has no torsion-free metric connection with positive sectional curvature" is a little loose, because the statement ranges over all smooth metrics g with one connection per chart, not a single global connection. That is a wording issue, not a mismatch.
- **From wild: NO. This is a restatement.** The fundamental theorem of Riemannian geometry says a torsion-free metric-compatible connection is exactly the Levi-Civita connection, the one given by the Koszul formula. So `HopfConnPositive` is just `HopfPositiveSectional` with the same Γ, under a textbook-equivalent description. The proof uses the Hypothesis only to make that substitution, and the English admits that the Result "is the Hopf question itself". Nothing new is derived. The work is the routine step from compatibility and zero torsion to the Koszul formula, and the hypothesis is then quoted as it stands.
- **Worse: the Hypothesis is probably false.** On 19 August 2026, Simon Brendle and Pei-Ken Hung posted a preprint, arXiv:2608.19068, titled "A metric on S² × S² with positive sectional curvature". It is built as a third-order perturbation of a Cheeger-deformed product metric. MathWorld and a follow-up arXiv paper treat it as settling this case of the Hopf question negatively. If it holds up, the Hypothesis is false, and so is the Result, since the two are classically equivalent. The "Status: open" line in the hypothesis entry is out of date. I did not check the proof or whether it has been peer-reviewed.
- **Novelty.** The step from Koszul form to axiomatic form is the standard uniqueness of the Levi-Civita connection. The Result is the Hopf question for S²×S², which is known and now apparently answered in the negative.
- **Verdict:** Not worth keeping. It is a trivial reformulation of the hypothesis, and that hypothesis is now likely refuted.
- **Searches:** "Hopf conjecture S2 x S2 positive sectional curvature Levi-Civita…" and "Brendle Hung 2026 positive sectional curvature metric S^2 x S^2 arXiv".

Sources:
- [arXiv 2608.19068 – A metric on S²×S² with positive sectional curvature](https://arxiv.org/pdf/2608.19068)
- [Emergent Mind summary of 2608.19068](https://www.emergentmind.com/papers/2608.19068)
- [MathWorld – Hopf Conjecture](https://mathworld.wolfram.com/HopfConjecture.html)
- [arXiv 2608.20888 – Almost Positive Sectional Curvature with Bounded Geometry on S²×S²](https://arxiv.org/pdf/2608.20888)
- [Wikipedia – Hopf conjecture](https://www.Wikipedia.org/wiki/Hopf_conjecture)
- [arXiv 1402.7255 – On a generalized conjecture of Hopf with symmetry](https://arxiv.org/pdf/1402.7255)
- [arXiv 1210.0043 – Positive biorthogonal curvature on S²×S²](https://arxiv.org/pdf/1210.0043)
