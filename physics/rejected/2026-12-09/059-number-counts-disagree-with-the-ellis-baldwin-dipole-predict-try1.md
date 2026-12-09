# Number counts disagree with the Ellis–Baldwin dipole predicted from the CMB: an excess of sources in one direction and a deficit in another

- Hypothesis: #59 The cosmological principle is false ([file](../../hypotheses/059-the-cosmological-principle-is-false.md), [Lean](../../formal/H059.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [059-number-counts-disagree-with-the-ellis-baldwin-dipole-predict-try1.lean](059-number-counts-disagree-with-the-ellis-baldwin-dipole-predict-try1.lean)

## Result
For a sky direction n, define the residual dipole as the observed fractional count excess minus the excess predicted from the kinematic reading of the CMB dipole:

residual(n) = (N(n)/n̄ − 1) − (2 + x(1+α)) · (T(n)/T₀ − 1).

The result says there are two directions with opposite signs:

* **Excess:** in one direction residual(n) > 0. There are more sources than the observer's motion through the CMB explains.
* **Deficit:** in another direction residual(m) < 0. There are fewer sources than that motion explains.

In both directions the radio-source or quasar sky has an anomaly that the CMB-measured motion cannot account for. In the excess direction the residual is exactly (2 + x(1+α)) · |v_Mat − v_CMB| / c. In the opposite direction it is the negative of that.

## How it follows from the hypothesis
1. `K_pos`: the Ellis–Baldwin factor K = 2 + x(1+α) is strictly positive because x > 0 and α > 0.
2. `residual_eq`: substituting the kinematic CMB law and the Ellis–Baldwin count law gives residual(n) = K · ⟨v_Mat − v_CMB, n⟩ / c. The monopoles n̄ and T₀ cancel.
3. By the hypothesis, d = v_Mat − v_CMB is nonzero, so ‖d‖ > 0. The vectors u = d/‖d‖ and −u are unit vectors, so both are points on the celestial sphere.
4. ⟨d, u⟩ = ‖d‖⁻¹‖d‖² = ‖d‖, so residual(u) = K‖d‖/c > 0.
5. ⟨d, −u⟩ = −‖d‖, so residual(−u) = −K‖d‖/c < 0.

## Why the hypothesis is needed
Suppose matter and the CMB share a rest frame (v_Mat = v_CMB). Then step 2 shows the residual is zero in every direction, so there is no excess or deficit anywhere. `needs` proves this for the world where both velocities are zero.

The converse also holds (`reverse`). If the residual is nonzero in even one direction, then v_Mat ≠ v_CMB. So the result is an observable form of the hypothesis, and the two are equivalent.

```lean
/-- Count anisotropy left over after subtracting the Ellis–Baldwin dipole predicted
from the CMB dipole. -/
def residual (w : World) (n : S2) : ℝ :=
  (w.counts n / w.nbar - 1) - (2 + w.x * (1 + w.alpha)) * (w.cmbTemp n / w.T0 - 1)

def Result (w : World) : Prop :=
  ∃ n m : S2, 0 < residual w n ∧ residual w m < 0
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH fails.** `Result` only says that some direction n has a positive residual and some direction m has a negative one. The English claims more than that. It gives the exact size of the excess, K·‖v_Mat − v_CMB‖/c. It says the deficit lies in the "opposite direction", meaning m = −n. It also says the result is equivalent to the hypothesis. None of these is in `Result`. They belong to side lemmas (`residual_eq`, `reverse`), not the stated proposition. Reading "the radio sky has an anomaly the CMB motion cannot account for" as being about the physical sky, rather than this toy model, also goes beyond what the formal statement says.
- **FROM_WILD fails.** Inside the `World` model the residual is exactly K·⟨v_Mat − v_CMB, n⟩/c with K > 0. So `Result` says only that a nonzero linear functional takes both signs on the unit sphere, which is basic linear algebra. The hypothesis v_Mat ≠ v_CMB is used once, to make that functional nonzero. The writeup itself says Result ⟺ Hypothesis (`reverse`), so the result is the hypothesis restated in terms of observables. The physics content, including the Ellis–Baldwin formula and the kinematic CMB dipole, was put in as modelling axioms. The proof uses none of the contested parts: real data, the size of the dipole, systematics, or clustering. The "wild" part of the hypothesis, that standard cosmology fails, plays no role.
- **NOVELTY: already known.** Comparing the Ellis–Baldwin number-count dipole with the dipole predicted from the CMB velocity is exactly the test Secrest et al. ran. They found the quasar dipole was about twice the kinematic expectation and rejected the purely kinematic reading at 4.9σ. Later work extended this: Secrest et al. 2022 at >5σ, and Dam et al. 2023 at 5.7σ in a Bayesian analysis. A 2025 reassessment argues the significance falls to about 3.3σ once the clustering dipole is modelled. Ellis & Baldwin (1984) already state that a residual is nonzero exactly when the two rest frames differ. Search run: "Ellis Baldwin test quasar dipole exceeds kinematic expectation from CMB dipole Secrest 2021".
- **Verdict:** not worth keeping. The result is a sign-split restatement of the hypothesis inside a linear first-order model, its English overstates the formal statement, and the idea is decades old.

Sources:
- [Secrest et al. 2021, arXiv:2009.14826](https://arxiv.org/pdf/2009.14826)
- [Oxford ORA (cosmic dipole anomaly, Secrest 2022 significance)](https://ora.ox.ac.uk/objects/uuid:28ed9d59-98eb-4bcd-82ac-ebac079567cf/files/rvh53wz25g)
- [Dam et al., arXiv:2311.14938](https://arxiv.org/pdf/2311.14938)
- [CatWISE2020 quasar dipole reassessment, arXiv:2511.00822](https://arxiv.org/html/2511.00822v1)
- [On the kinematic cosmic dipole tension, arXiv:2111.03616](https://ar5iv.arxiv.org/html/2111.03616)
- [arXiv:2212.07733](https://arxiv.org/pdf/2212.07733.pdf)
- [arXiv:2602.05700](https://arxiv.org/html/2602.05700v3)
