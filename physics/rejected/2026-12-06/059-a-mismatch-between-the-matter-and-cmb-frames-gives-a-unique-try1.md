# A mismatch between the matter and CMB frames gives a unique sky direction of maximal excess in source counts

- Hypothesis: #59 The cosmological principle is false ([file](../../hypotheses/059-the-cosmological-principle-is-false.md), [Lean](../../formal/H059.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [059-a-mismatch-between-the-matter-and-cmb-frames-gives-a-unique-try1.lean](059-a-mismatch-between-the-matter-and-cmb-frames-gives-a-unique-try1.lean)

## Result
Use the CMB temperature dipole to predict the source counts: convert the CMB temperature anisotropy into the expected Ellis–Baldwin count dipole, `nbar (1 + (2 + x(1+α)) (T(n)/T0 − 1))`. Call the observed counts minus this prediction the residual. If matter and the CMB do not share a rest frame, the residual has a single direction where it is largest. The residual is strictly positive there, and every other direction on the sky has a strictly smaller residual. Put simply, an excess dipole that cannot be explained by our motion against the CMB picks out one point on the celestial sphere.

## How it follows from the hypothesis
1. Closed form of the residual (`residual_eq`). Substitute the kinematic CMB law and the Ellis–Baldwin law. The factor `T0` cancels, and the residual becomes `K · ⟨vMat − vCMB, n⟩`, where `K = nbar (2 + x(1+α)) / c`.
2. `K > 0`, because `nbar, x, α, c > 0`.
3. The hypothesis `vMat ≠ vCMB` makes `u = vMat − vCMB` nonzero. So `n₀ = u/‖u‖` is a point on the unit sphere.
4. `⟨u, n₀⟩ = ‖u‖ > 0`, so the residual at `n₀` is `K‖u‖ > 0`.
5. For any other direction `m`, Cauchy–Schwarz gives `⟨u, m⟩ ≤ ‖u‖‖m‖ = ‖u‖`. If equality held, the equality case would force `u = ‖u‖ m`, so `m = n₀`. For `m ≠ n₀` the inequality is therefore strict, and multiplying by `K > 0` gives a strictly smaller residual.

## Why the hypothesis is needed
If `vMat = vCMB`, then `u = 0` and the residual is zero in every direction. No direction then has a positive residual, so Result fails (`needs`, using the world where both velocities are 0). The converse also holds (`reverse`): any world satisfying Result has `vMat ≠ vCMB`. So Result is equivalent to the hypothesis under these modelling assumptions.

```lean
/-- Observed counts minus the counts predicted by converting the CMB temperature
anisotropy into the expected Ellis–Baldwin dipole. -/
def residual (w : World) (n : S2) : ℝ :=
  w.counts n - w.nbar * (1 + (2 + w.x * (1 + w.alpha)) * (w.cmbTemp n / w.T0 - 1))

/-- There is a strictly preferred sky direction: the residual is positive there and
strictly smaller in every other direction. -/
def Result (w : World) : Prop :=
  ∃ n : S2, 0 < residual w n ∧ ∀ m : S2, m ≠ n → residual w m < residual w n
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English headline says the residual is strictly positive at one direction and strictly smaller everywhere else. `Result` says exactly that, no more. The "Why the hypothesis is needed" section claims the converse and the equivalence. Those are separate theorems (`needs`, `reverse`), not part of `Result`, and they do not overstate it.
- **FROM_WILD: NO. Result is the hypothesis restated.** The modelling laws in `World` make the residual identically K·⟨vMat − vCMB, n⟩ with K > 0. A linear functional ⟨u, ·⟩ on the unit sphere has a unique strict maximum, at u/‖u‖, exactly when u ≠ 0. That is just the equality case of Cauchy–Schwarz. So Result ⇔ (vMat ≠ vCMB), and the author proves this themselves with `reverse`. The hypothesis supplies only u ≠ 0, which is the hypothesis itself. Nothing about anisotropy, preferred directions, or "standard cosmology collapses" enters the proof.
- **The physics is assumed, not derived.** "A frame mismatch shows up as an excess count dipole pointing along the relative velocity" is built into the modelling axioms `cmb_kinematic` and `counts_ellisBaldwin`. That is the definition of the Ellis–Baldwin test, not a consequence of the wild claim.
- **Weak modelling point.** The model only allows a kinematic difference between the frames: the matter dipole is forced to be (2 + x(1+α))·vMat/c. A genuine intrinsic or structural anisotropy, or source evolution (the Dalang & Bonvin objection), is outside the model. So Result does not even capture the real "cosmological principle false" scenario.
- **NOVELTY: KNOWN.** Comparing the number-count dipole with the CMB-predicted Ellis–Baldwin dipole, and reading any excess as a frame mismatch with a direction, is exactly the test in Secrest et al. 2021. It is standard in all follow-ups and reviews: the quasar dipole is about 2× the kinematic expectation, at 4.9σ, about 27° from the CMB direction. DESI DR1 finds it consistent with the kinematic interpretation.
- **Verdict:** not worth keeping. It is a tautological repackaging of the hypothesis through a linear model plus Cauchy–Schwarz.
- **Search:** "Ellis-Baldwin test quasar dipole direction excess over CMB kinematic expectation Secrest".

Sources:
- [Secrest et al., A Test of the Cosmological Principle with Quasars (arXiv:2009.14826)](https://arxiv.org/pdf/2009.14826)
- [ar5iv version](https://ar5iv.arxiv.org/html/2009.14826)
- [arXiv:2602.05700](https://arxiv.org/html/2602.05700v3)
- [arXiv:2404.07929](https://arxiv.org/html/2404.07929v1)
- [arXiv:2501.06450](https://arxiv.org/pdf/2501.06450v1)
- [Testing the cosmological principle with quasars (arXiv:2606.00551)](https://arxiv.org/pdf/2606.00551)
- [ORA Oxford](https://ora.ox.ac.uk/objects/uuid:b01c918d-2e87-4753-afd2-cd69bb86a302/files/s2n49t3905)
- [INSPIRE](https://inspirehep.net/files/0b9ae4ada9dccee97e34a1721c34f12e)
