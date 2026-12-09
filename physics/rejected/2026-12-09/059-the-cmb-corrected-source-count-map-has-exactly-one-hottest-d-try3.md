# The CMB-corrected source-count map has exactly one hottest direction on the sky

- Hypothesis: #59 The cosmological principle is false ([file](../../hypotheses/059-the-cosmological-principle-is-false.md), [Lean](../../formal/H059.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [059-the-cmb-corrected-source-count-map-has-exactly-one-hottest-d-try3.lean](059-the-cmb-corrected-source-count-map-has-exactly-one-hottest-d-try3.lean)

## Result
Build one sky map from the two observed maps alone:

R(n) = δN/N̄ (n) − (2 + x(1+α)) · δT/T₀ (n).

This subtracts the count dipole that the CMB kinematic dipole predicts through the Ellis–Baldwin relation. No velocity is fitted. If matter and the CMB do not share a rest frame, R has a positive value at one direction n₀, and R is strictly smaller in every other direction. So the two observed maps together pick out one point on the celestial sphere, and that point is a strict global maximum. The converse is also proved: if R has a direction with a positive maximum like this, then the frames differ. With a shared rest frame, R is zero everywhere and no direction stands out.

## How it follows from the hypothesis
1. (`R_eq`) Put the kinematic CMB law and the Ellis–Baldwin law into R. The monopoles cancel and the CMB term absorbs the CMB-frame part of the count dipole. What is left is R(n) = (A/c)⟨v_Mat − v_CMB, n⟩, where A = 2 + x(1+α) > 0 (`A_pos`).
2. By the hypothesis, d = v_Mat − v_CMB ≠ 0. So ‖d‖ > 0, and n₀ = d/‖d‖ is a unit vector, which means it is a point of the sky.
3. Write d = ‖d‖ n₀. Then ⟨d, m⟩ = ‖d‖⟨n₀, m⟩.
4. (`inner_unit`) For unit vectors, ⟨n₀, m⟩ = 1 − ‖n₀ − m‖²/2. So R(m) = (A/c)‖d‖(1 − ‖n₀ − m‖²/2).
5. At m = n₀ this gives R = (A/c)‖d‖ > 0. For m ≠ n₀ we have ‖n₀ − m‖² > 0, so R(m) is strictly smaller.
6. (`reverse`) If v_Mat = v_CMB, then R(n) = (A/c)⟨0, n⟩ = 0 for every n. No direction has a positive value, so Result implies the Hypothesis.

## Why the hypothesis is needed
Take the world `mkWorld 0 0`, where the two frames coincide. There R is identically zero, so no direction has R > 0 and Result fails. The direction picked out is exactly where the two rest frames disagree. Without that disagreement the combined map is perfectly isotropic.

```lean
/-- Observable cross residual: fractional count anisotropy minus the count anisotropy that the
CMB temperature anisotropy predicts through the Ellis–Baldwin amplification `2 + x(1+α)`. -/
def crossResidual (w : World) (n : S2) : ℝ :=
  w.counts n / w.nbar - 1 - (2 + w.x * (1 + w.alpha)) * (w.cmbTemp n / w.T0 - 1)

/-- The cross residual map has a positive, strict, unique global maximum on the sky:
a single preferred direction determined by the observed maps alone. -/
def Result (w : World) : Prop :=
  ∃ n : S2, 0 < crossResidual w n ∧ ∀ m : S2, m ≠ n → crossResidual w m < crossResidual w n
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** `Result` says only that some direction n has crossResidual > 0 and is a strict, unique global maximum. The English text claims more than that.
  - It says the converse is proved and that R ≡ 0 when the frames are shared. Neither is part of `Result`; at best they are separate lemmas (`reverse`, `notAlways`) that were not shown here.
  - It says the direction is "determined by the observed maps alone". But crossResidual uses the model parameters x, α, n̄ and T₀, which come from the `World` structure and are not read off the maps. In practice x and α are fitted from the catalogue, and that choice is exactly what the real debate is about.
  - The headline "exactly one hottest direction" fits `Result`. The rest of the text does not, so MATCH fails.
- **FROM_WILD:** Once the two first-order modelling laws (kinematic CMB dipole, Ellis–Baldwin) are substituted, crossResidual(n) = (A/c)⟨v_Mat − v_CMB, n⟩. After that, `Result` is just a fact about the unit sphere: a nonzero linear functional ⟨d, ·⟩ has a unique positive maximum at d/‖d‖.
  - The hypothesis is used only as d ≠ 0. With the converse, `Result` is equivalent to `Hypothesis` under the model, so it is a restatement of "v_Mat ≠ v_CMB" as "the difference dipole has a direction".
  - Nothing about anisotropy on the largest scales, dark energy or the failure of FLRW is used. The physics comes only from the linear modelling assumptions. The wild part does no work.
  - The model also leaves out real issues: intrinsic clustering dipole, shot noise, masks and higher multipoles. In real data the residual map is never a pure dipole, so "unique strict max" has no observational bite.
- **NOVELTY:** Subtracting the CMB-predicted Ellis–Baldwin dipole D = [2 + x(1+α)]β from the observed count dipole, and reading off the leftover direction and amplitude, is exactly the Secrest et al. test (2021, 2022). Ellis & Baldwin (1984) is the foundation. The idea that "the residual points at the frame mismatch" is the standard reading of that test.
  - Search: "Ellis-Baldwin test quasar dipole minus CMB kinematic expectation residual dipole direction Secrest".
  - Sources: [arXiv:2009.14826](https://arxiv.org/abs/2009.14826), [ar5iv version](https://ar5iv.arxiv.org/html/2009.14826), [arXiv:2206.05624](https://pdf.arxiv.org/pdf/2206.05624), [arXiv:2405.09762 (reassessment)](https://arxiv.org/html/2405.09762v2), [arXiv:2511.00822](https://arxiv.org/pdf/2511.00822), [A&A 708, A307 (2026)](https://www.aanda.org/articles/aa/epub2/2026/04/aa56955-25/aa56955-25.epub).
- **Verdict:** Don't keep it. Under the model it says the same thing as the hypothesis, the core step is elementary linear algebra, and the physical idea is the known Secrest/Ellis–Baldwin test.
