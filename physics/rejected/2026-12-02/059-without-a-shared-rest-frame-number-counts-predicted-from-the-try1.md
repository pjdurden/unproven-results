# Without a shared rest frame, number counts predicted from the CMB dipole are too high in one direction and too low in the opposite one

- Hypothesis: #59 The cosmological principle is false ([file](../../hypotheses/059-the-cosmological-principle-is-false.md), [Lean](../../formal/H059.lean))
- Date: 2026-12-02
- Status: REJECTED
- Lean: [059-without-a-shared-rest-frame-number-counts-predicted-from-the-try1.lean](059-without-a-shared-rest-frame-number-counts-predicted-from-the-try1.lean)

## Result
Take the CMB temperature map, the monopole temperature T0, the mean count nbar, the count slope x and the spectral index α. These are all observable, so you can predict the source counts that a purely kinematic dipole would give if matter shared the CMB rest frame:

predicted(n) = nbar (1 + (2 + x(1+α)) (T(n)/T0 − 1)).

The residual is the observed counts minus this prediction. If matter and the CMB do not share a rest frame, there is a sky direction n where the observed counts are strictly higher than predicted, and in the opposite direction −n they are strictly lower. So the residual is not a monopole offset or a rescaling. It is a real dipole, positive in one hemisphere and negative in the other. The converse is also proved: a residual like this exists only when the two frames differ.

## How it follows from the hypothesis
1. `residual_eq`: put the kinematic CMB law and the Ellis–Baldwin law into the residual. Since T(n)/T0 − 1 = ⟨vCMB, n⟩/c, the residual is nbar (2 + x(1+α)) ⟨vMat − vCMB, n⟩ / c.
2. Under the hypothesis, d = vMat − vCMB is not zero, so ‖d‖ > 0.
3. Let u = d/‖d‖. This is a unit vector, so u and −u are both points on the celestial sphere.
4. ⟨d, u⟩ = ‖d‖⁻¹ ‖d‖² > 0, and ⟨d, −u⟩ = −⟨d, u⟩ < 0.
5. nbar > 0 and c > 0, and 2 + x(1+α) > 0 because x, α > 0. So the residual is positive at u and negative at −u.

## Why the hypothesis is needed
If vMat = vCMB, the residual is zero in every direction (`residual_zero_of_eq`), so it can never be positive anywhere. The world `mkWorld 0 0` is an example where Result fails. `reverse` uses the same lemma to show that Result implies the Hypothesis, which makes the two equivalent.

```lean
/-- Observed counts minus the counts predicted from the CMB temperature map if matter
shared the CMB rest frame. -/
def residual (w : World) (n : S2) : ℝ :=
  w.counts n - w.nbar * (1 + (2 + w.x * (1 + w.alpha)) * (w.cmbTemp n / w.T0 - 1))

def Result (w : World) : Prop :=
  ∃ n m : S2, (m : EuclideanSpace ℝ (Fin 3)) = -(n : EuclideanSpace ℝ (Fin 3)) ∧
    0 < residual w n ∧ residual w m < 0
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The headline sentence is accurate as far as it goes. A positive residual at n means the CMB-based prediction is too low there, and a negative residual at −n means it is too high there. But the English text claims more than `Result` states:
  - It says the residual is "positive in one hemisphere and negative in the other." `Result` only gives one pair of opposite points, n and −n, with opposite signs. It says nothing about hemispheres.
  - It says the residual is "not a monopole offset or a rescaling." A sign flip between opposite points does rule out a pure monopole. It does not rule out a rescaling: if vMat = k·vCMB with k ≠ 1, the CMB-predicted dipole is just rescaled, and `Result` still holds.
  - It says "the converse is also proved." That is the separate `reverse` theorem, not `Result`.
  Because of these extra claims, the answer is NO.
- **FROM_WILD.** The `World` structure assumes both effects are exactly linear: T = T0(1 + ⟨vCMB,n⟩/c) and counts = n̄(1 + A⟨vMat,n⟩/c) with A > 0. Given that, the residual is n̄·A·⟨vMat − vCMB, n⟩/c by direct substitution. Saying this is nonzero with opposite signs at opposite points is just saying vMat − vCMB ≠ 0, which is the Hypothesis itself. The model writes it a second time as a dipole on the sphere. The proof that Hypothesis and `Result` are equivalent confirms it is a restatement. The only things doing work are the modelling assumptions and the fact that a nonzero vector d has ⟨d, d/‖d‖⟩ > 0. None of it uses physics from the anisotropy claim. Everything that makes the real claim hard sits outside the model: shot noise, masks, source evolution, clustering dipoles, and the possibility of an intrinsic dipole that isn't a frame mismatch.
- **NOVELTY.** This is the Ellis–Baldwin test (1984) itself. Ellis and Baldwin predicted a count dipole of amplitude [2 + x(1+α)]v/c. Comparing it with the CMB-inferred v, and reading a nonzero residual as a frame mismatch, is exactly what Secrest et al. did in 2021 and 2025 and the subject of the "Forty years of the Ellis–Baldwin test" review. Search used: "Ellis Baldwin test number count dipole amplitude direction compared CMB dipole kinematic prediction excess".
  - [Secrest et al., Forty years of the Ellis–Baldwin test (arXiv:2501.06450)](https://arxiv.org/pdf/2501.06450v1)
  - [The Ellis–Baldwin test, Phil. Trans. R. Soc. A (PMC11821290)](https://www.ncbi.nlm.nih.gov/pmc/articles/PMC11821290/)
  - [Wagenveld et al., The kinematic contribution to the cosmic number count dipole (arXiv:2503.02470)](https://arxiv.org/pdf/2503.02470)
  - [The expected kinematic matter dipole is robust against source evolution (arXiv:2404.07929)](https://arxiv.org/pdf/2404.07929)
  - [Oxford ORA paper on the number count dipole](https://ora.ox.ac.uk/objects/uuid:b01c918d-2e87-4753-afd2-cd69bb86a302/files/s2n49t3905)
- **Verdict.** Not worth keeping. It restates the hypothesis through the model's linear assumptions, and the English text overstates what `Result` proves.
