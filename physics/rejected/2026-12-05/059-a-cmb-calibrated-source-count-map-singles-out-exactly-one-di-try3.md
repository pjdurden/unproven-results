# A CMB-calibrated source-count map singles out exactly one direction on the sky

- Hypothesis: #59 The cosmological principle is false ([file](../../hypotheses/059-the-cosmological-principle-is-false.md), [Lean](../../formal/H059.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [059-a-cmb-calibrated-source-count-map-singles-out-exactly-one-di-try3.lean](059-a-cmb-calibrated-source-count-map-singles-out-exactly-one-di-try3.lean)

## Result
The residual below is built only from observed quantities: the source counts and their mean, the CMB temperature map and its mean, the measured count slope x and the measured spectral index α. It is the CMB-calibrated count residual

R(n) = counts(n)/n̄ − 1 − (2 + x(1+α)) · (T(n)/T₀ − 1).

This map takes the CMB dipole, uses it to predict the Ellis–Baldwin count dipole, and subtracts that prediction. The result is that R reaches its maximum over the celestial sphere at exactly one direction. So the sky has a unique preferred direction, and you can find it from observations alone without knowing any velocity.

## How it follows from the hypothesis
1. (`residual_eq`) Apply the kinematic CMB model and the Ellis–Baldwin count model. The monopoles cancel and the amplification factor K = 2 + x(1+α) factors out. This gives R(n) = (K/c)·⟨vMat − vCMB, n⟩.
2. (`Kfactor_pos`) K > 0 because x > 0 and α > 0, so K/c > 0.
3. (`unique_max`, existence) The hypothesis gives d = vMat − vCMB ≠ 0, so d/‖d‖ is a point on the sphere. By Cauchy–Schwarz, ⟨d, m⟩ ≤ ‖d‖ for every unit vector m. At d/‖d‖ the value equals ‖d‖, so this point is a maximizer.
4. (`unique_max`, uniqueness) Suppose n is any maximizer. Then ⟨d, n⟩ ≥ ‖d‖, so ⟨d, n⟩ = ‖d‖·‖n‖. That is the equality case of Cauchy–Schwarz, which forces d = ‖d‖·n, so n = d/‖d‖.
5. (`main`) Putting steps 1 to 4 together: when the two frames differ, R has exactly one maximizing direction.

## Why the hypothesis is needed
If matter and the CMB share a rest frame, step 1 gives R ≡ 0. Then every direction is a maximizer. The sphere contains two distinct points, e and −e, so the maximizer is not unique (`two_points`, `not_result_of_eq`). `needs` uses the world with vMat = vCMB = 0.

`reverse` proves the converse in every World: if the residual map has a unique peak, the two rest frames differ.

```lean
/-- Shorthand for 3-dimensional Euclidean space. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The Ellis–Baldwin amplification factor `2 + x(1+α)`. -/
def Kfactor (w : World) : ℝ := 2 + w.x * (1 + w.alpha)

/-- CMB-calibrated count residual, built only from observed maps, means, slope and index:
fractional count excess minus the Ellis–Baldwin factor times the fractional CMB excess. -/
def residual (w : World) (n : S2) : ℝ :=
  w.counts n / w.nbar - 1 - Kfactor w * (w.cmbTemp n / w.T0 - 1)

/-- The residual sky map has exactly one direction of maximum: a unique preferred direction. -/
def Result (w : World) : Prop :=
  ∃! n : S2, ∀ m : S2, residual w m ≤ residual w n
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** Result says the residual map R has exactly one maximum on S². The English says the same thing. Its gloss that R is "built only from observed quantities" is fair, since T₀ and n̄ are the map means and x, α are measured. Calling the maximum a "preferred direction" is interpretation, not an extra formal claim. One small problem: within the model, "you can find it without knowing any velocity" is true but empty. The maximum is just (vMat − vCMB)/‖vMat − vCMB‖.
- **FROM_WILD: NO. The result restates the hypothesis.**
  - Under the model's own assumptions (an exact first-order kinematic CMB dipole and an exact Ellis–Baldwin count dipole), R(n) = (K/c)·⟨vMat − vCMB, n⟩ with K > 0. The physics in that step comes entirely from the modelling assumptions.
  - What is left is plain math. A linear function ⟨d, ·⟩ on the unit sphere has a unique maximum if and only if d ≠ 0. That is the equality case of Cauchy–Schwarz.
  - The submitter's own `reverse` theorem proves Result → Hypothesis in every World. So Result is equivalent to `vMat ≠ vCMB`, just written as "the residual linear function is not identically zero."
  - Nothing here touches the contested empirical content: whether the quasar excess is real (about 5σ in Secrest et al.), how big it is, or what it means for dark energy. The hypothesis is used only through d ≠ 0, which is decorative.
  - The model is also too rigid for the "if true" claim. It has no intrinsic clustering, no shot noise, no masks and no evolution, so any frame mismatch shows up as a perfect pure dipole.
- **NOVELTY: KNOWN.** The residual is the standard Ellis–Baldwin test. You predict the count dipole from the CMB velocity using D = [2 + x(1+α)]v/c and compare it with the observed count dipole, then read off the excess dipole's direction. Ellis & Baldwin (1984) introduced this, and Secrest et al. (2021) did exactly this with quasars, finding the dipole about 27° from the CMB direction at 4.9σ. A 2025 review covers the test's history. The "unique direction" property of a nonzero dipole is textbook.
- **Search:** one query, "Ellis-Baldwin test quasar dipole compared with CMB-predicted kinematic dipole direction Secrest". Sources: [arXiv:2009.14826](https://arxiv.org/abs/2009.14826), [ar5iv version](https://ar5iv.labs.arxiv.org/html/2009.14826), [Forty years of the Ellis–Baldwin test, arXiv:2501.06450](https://arxiv.org/pdf/2501.06450v1), [Bashir et al. reassessment, arXiv:2511.00822](https://arxiv.org/pdf/2511.00822), [arXiv:2212.04925](https://arxiv.org/pdf/2212.04925), [arXiv:2606.00551](https://arxiv.org/pdf/2606.00551). The reassessment's revised 3.63σ excess comes from a search snippet that I didn't check against the full paper.
- **Verdict:** not worth keeping. It is a definitional restatement plus Cauchy–Schwarz, and the construction is the already-standard Ellis–Baldwin test.
