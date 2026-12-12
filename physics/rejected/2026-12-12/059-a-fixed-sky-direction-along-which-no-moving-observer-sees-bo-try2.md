# A fixed sky direction along which no moving observer sees both the CMB and the source counts as isotropic

- Hypothesis: #59 The cosmological principle is false ([file](../../hypotheses/059-the-cosmological-principle-is-false.md), [Lean](../../formal/H059.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [059-a-fixed-sky-direction-along-which-no-moving-observer-sees-bo-try2.lean](059-a-fixed-sky-direction-along-which-no-moving-observer-sees-bo-try2.lean)

## Result
The setup works to first order in v/c. Give the observer an extra velocity δ. The CMB temperature map and the source count map then each pick up their own kinematic Doppler or aberration term: `T0 ⟨δ,n⟩/c` for the temperature and `nbar D ⟨δ,n⟩/c` for the counts, where `D = 2 + x(1+α)` is the Ellis–Baldwin amplification. For each direction n, define the combined anisotropy as the fractional temperature fluctuation plus the fractional count fluctuation divided by D.

If the matter frame and the CMB frame differ, there is one fixed direction n* on the sky and a threshold ε > 0 such that every boosted observer, at any velocity δ, sees a combined anisotropy of at least ε along n*. No change of observer velocity can make both skies isotropic along n*, so that direction is singled out for every observer, not just for the one we started with.

## How it follows from the hypothesis
1. For any δ and n, the boosted temperature fluctuation equals `(⟨vCMB,n⟩ + ⟨δ,n⟩)/c`. This uses the kinematic CMB law and factors out T0 (`temp_fluct`).
2. The boosted count fluctuation equals `D(⟨vMat,n⟩ + ⟨δ,n⟩)/c`. This uses the Ellis–Baldwin law (`counts_fluct`).
3. D > 0 and c > 0, so the combined anisotropy is `(|a| + |b|)/c`, with `a = ⟨vCMB,n⟩+⟨δ,n⟩` and `b = ⟨vMat,n⟩+⟨δ,n⟩`. Because `b − a ≤ |b| + |a|`, the δ terms cancel and the anisotropy is at least `(⟨vMat,n⟩ − ⟨vCMB,n⟩)/c` for every δ (`anis_ge`).
4. The hypothesis gives u = vMat − vCMB ≠ 0, so ‖u‖ > 0 and n* = u/‖u‖ is a unit vector on the sky.
5. Along n*, `⟨vMat,n*⟩ − ⟨vCMB,n*⟩ = ⟨u,u⟩/‖u‖ = ‖u‖`. So for every δ, the combined anisotropy along n* is at least ε = ‖u‖/c > 0.

## Why the hypothesis is needed
Take a world where vMat = vCMB = 0. The unboosted observer (δ = 0) sees exactly zero combined anisotropy in every direction, so for each n and each ε > 0 the bound fails. When the frames coincide, every direction can be made isotropic in both maps at once by a single boost.

```lean
/-- The Ellis–Baldwin amplification factor `2 + x(1+α)`. -/
def ebAmp (w : World) : ℝ := 2 + w.x * (1 + w.alpha)

/-- CMB temperature seen by an observer with an extra velocity `δ` (first order Doppler). -/
def boostedTemp (w : World) (δ : EuclideanSpace ℝ (Fin 3)) (n : S2) : ℝ :=
  w.cmbTemp n + w.T0 * @inner ℝ _ _ δ (n : EuclideanSpace ℝ (Fin 3)) / w.c

/-- Source counts seen by an observer with an extra velocity `δ` (first order Ellis–Baldwin). -/
def boostedCounts (w : World) (δ : EuclideanSpace ℝ (Fin 3)) (n : S2) : ℝ :=
  w.counts n + w.nbar * ebAmp w * @inner ℝ _ _ δ (n : EuclideanSpace ℝ (Fin 3)) / w.c

/-- Combined anisotropy along `n` for the boosted observer: fractional temperature fluctuation
plus fractional count fluctuation normalised by the Ellis–Baldwin factor. -/
def anis (w : World) (δ : EuclideanSpace ℝ (Fin 3)) (n : S2) : ℝ :=
  |boostedTemp w δ n / w.T0 - 1| + |boostedCounts w δ n / w.nbar - 1| / ebAmp w

/-- There is a fixed sky direction along which every observer, whatever its velocity,
sees a combined CMB plus source count anisotropy bounded away from zero. -/
def Result (w : World) : Prop :=
  ∃ n : S2, ∃ ε : ℝ, 0 < ε ∧ ∀ δ : EuclideanSpace ℝ (Fin 3), ε ≤ anis w δ n
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English matches `Result`: there is a direction n and an ε > 0 such that, for every δ, the temperature fluctuation along n plus the count fluctuation divided by D is at least ε. One wording quibble: "isotropic along a direction" is loose. A first-order dipole map is never isotropic at a single point. What the Lean actually says is that no boost makes both fluctuations vanish at n. The "How it follows" section states that correctly, so I don't count it as overclaiming.
- **From wild: NO, it is a restatement.** The hypothesis is `vMat ≠ vCMB`. Inside the model, the CMB dipole is exactly `vCMB + δ` and the count dipole is exactly D·(`vMat + δ`). "No single δ cancels both" is therefore the statement "the two vectors are different", plus the triangle inequality. Taking n* = u/‖u‖ and ε = ‖u‖/c just rewrites ‖vMat − vCMB‖ > 0. Nothing physical is derived. The cosmology's controversial content (the excess dipole, its significance, what it means for dark energy) is not used. That content is simply assumed as the inequality of two parameters. The "special direction" is, by definition, the direction of the velocity difference the hypothesis assumes. The "Why the hypothesis is needed" section only shows that the hypothesis is equivalent to the result, which confirms it is a restatement. The physics is also thin: the model fixes the matter dipole as purely kinematic and leaves out the clustering dipole and any intrinsic dipole. Those are exactly the alternatives debated in the literature, so the Lean cannot tell "different rest frames" apart from "an intrinsic or local-structure dipole".
- **Novelty: KNOWN.** The idea that, under the Ellis–Baldwin kinematic interpretation, a mismatched matter dipole means matter and radiation do not share a rest frame (or that there is an intrinsic dipole) is the standard framing of the cosmic dipole anomaly. Ellis & Baldwin 1984, Secrest et al. 2021 (4.9σ), and the 2025 colloquium all state it. The colloquium says the mismatch shows "either the rest frames in which matter and radiation appear isotropic are not the same or that there is an unexpected intrinsic dipole." Search: "Ellis-Baldwin test matter dipole CMB dipole mismatch no boost removes both dipoles rest frame."
- **Verdict:** not worth keeping. It is a tautological repackaging of the hypothesis inside a linear toy model.

Sources:
- [Colloquium: The Cosmic Dipole Anomaly (arXiv 2505.23526)](https://arxiv.org/html/2505.23526v2)
- [The expected kinematic matter dipole is robust against source evolution (arXiv 2404.07929)](https://arxiv.org/html/2404.07929v3)
- [The Ellis and Baldwin test of the Cosmic Dipole: multiple flux density cuts (arXiv 2605.27520)](https://arxiv.org/pdf/2605.27520)
- [Oxford ORA entry](https://ora.ox.ac.uk/objects/uuid:b01c918d-2e87-4753-afd2-cd69bb86a302/files/s2n49t3905)
- [arXiv 2501.06450](https://arxiv.org/pdf/2501.06450v1)
