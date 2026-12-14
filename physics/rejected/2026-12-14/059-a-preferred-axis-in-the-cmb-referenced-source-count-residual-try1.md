# A preferred axis in the CMB-referenced source-count residual

- Hypothesis: #59 The cosmological principle is false ([file](../../hypotheses/059-the-cosmological-principle-is-false.md), [Lean](../../formal/H059.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [059-a-preferred-axis-in-the-cmb-referenced-source-count-residual-try1.lean](059-a-preferred-axis-in-the-cmb-referenced-source-count-residual-try1.lean)

## Result
Use the observed CMB temperature dipole to predict the radio-source or quasar counts, assuming matter is at rest in the CMB frame: `predicted(n) = nbar (1 + (2 + x(1+α)) (T(n)/T0 - 1))`. Subtract this from the observed counts to get the residual sky. There is then a direction n* on the celestial sphere where the residual is strictly positive. In every other direction m, the size of the residual is at most its value at n*. So the residual sky has a real dipole with a well-defined axis, built only from observable maps. The converse also holds: such a direction exists only if the two rest frames differ.

## How it follows from the hypothesis
1. The Ellis–Baldwin factor K = 2 + x(1+α) is positive because x > 0 and α > 0.
2. Divide the kinematic CMB law by T0 and put it into the prediction. The residual then becomes exactly `residual(m) = (nbar K / c) ⟨vMat − vCMB, m⟩`. The CMB-frame part of the count dipole cancels.
3. The hypothesis gives d = vMat − vCMB ≠ 0, so ‖d‖ > 0. The direction n* = d/‖d‖ is therefore a point on the unit sphere.
4. ⟨d, n*⟩ = ‖d‖⁻¹ ‖d‖² = ‖d‖. With A = nbar K / c > 0, this gives residual(n*) = A‖d‖ > 0.
5. Cauchy–Schwarz with ‖m‖ = 1 gives |⟨d, m⟩| ≤ ‖d‖. So |residual(m)| ≤ A‖d‖ = residual(n*) for every m.

## Why the hypothesis is needed
If vMat = vCMB, step 2 makes the residual zero in every direction, so no direction has a positive residual. The `reverse` theorem proves this. `needs` then applies it to the world `mkWorld 0 0`, where both velocities are zero.

```lean
/-- The Ellis–Baldwin amplification factor `2 + x(1+α)`. -/
def ebFactor (w : World) : ℝ := 2 + w.x * (1 + w.alpha)

/-- Source counts predicted from the observed CMB dipole, assuming matter shares the CMB frame. -/
def predictedCounts (w : World) (n : S2) : ℝ :=
  w.nbar * (1 + ebFactor w * (w.cmbTemp n / w.T0 - 1))

/-- Observed counts minus CMB-predicted counts. -/
def residual (w : World) (n : S2) : ℝ := w.counts n - predictedCounts w n

/-- The residual sky has a strictly positive maximum direction dominating it everywhere in size. -/
def Result (w : World) : Prop :=
  ∃ n : S2, 0 < residual w n ∧ ∀ m : S2, |residual w m| ≤ residual w n
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
**1. Match.** The English says more than `Result` does. `Result` only says there is a point n with residual(n) > 0 and |residual(m)| ≤ residual(n) for every m.
- The English adds "the converse also holds", meaning the direction exists only if the frames differ. That is the separate `reverse`/`needs` theorems, not `Result`.
- It also calls the axis "well-defined" and the residual "a real dipole". `Result` says nothing about uniqueness and nothing about dipole (ℓ=1) structure. Any function whose positive maximum bounds its absolute value everywhere would satisfy it.
- The phrase "built only from observable maps" is also loose. The prediction needs x, α and nbar as known inputs, and T0 must be the true monopole.

**2. From the wild part.** The result is just the hypothesis restated through the model.
- The World structure assumes both the CMB dipole and the count dipole are purely kinematic. Then residual(m) = (nbar K / c)⟨vMat − vCMB, m⟩ by definition.
- `Result` then holds exactly when vMat − vCMB ≠ 0. That is the Hypothesis plus Cauchy–Schwarz on a linear function on the sphere.
- The physics content is the first-order Ellis–Baldwin formula, D = [2 + x(1+α)] v/c, which is a modelling assumption. The contested empirical question (is the excess real or a systematic?) is not touched. Lean has proved that a linear functional with a nonzero vector reaches a positive maximum on the unit sphere. That is not a physics result.
- The modelling also builds in what is disputed. Real data include an intrinsic clustering dipole, shot noise, masks and selection effects. Here any mismatch is put down to a frame offset by construction.

**3. Novelty.** This construction is the standard Ellis–Baldwin test: predict the count dipole from the kinematic CMB dipole and look at the excess. Secrest et al. 2021 does exactly this with CatWISE quasars, finding 4.9σ, about twice the expected amplitude, 27° from the CMB direction. Later work frames it as "the frames of the distant sources differ from the CMB frame" (Secrest et al. 2022), and there are further tests and reassessments. Nothing new here.

Verdict: don't keep it. It's a tautology inside the model, and the English overstates it.

Sources:
- [Secrest et al. 2021, arXiv:2009.14826](https://arxiv.org/pdf/2009.14826)
- [Secrest et al. 2022, A Challenge to the Standard Cosmological Model, arXiv:2206.05624](https://arxiv.org/pdf/2206.05624)
- [The CatWISE2020 Quasar dipole: A Reassessment, arXiv:2511.00822](https://arxiv.org/html/2511.00822v1)
- [Testing the cosmological principle with quasars, arXiv:2606.00551](https://arxiv.org/pdf/2606.00551)
- [arXiv:2501.06450](https://arxiv.org/pdf/2501.06450v1)
