# No observer, at any velocity, sees both the CMB and the source counts isotropic

- Hypothesis: #59 The cosmological principle is false ([file](../../hypotheses/059-the-cosmological-principle-is-false.md), [Lean](../../formal/H059.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [059-no-observer-at-any-velocity-sees-both-the-cmb-and-the-source-try2.lean](059-no-observer-at-any-velocity-sees-both-the-cmb-and-the-source-try2.lean)

## Result

Let δ = ‖vMat − vCMB‖ / (2c). Consider an observer moving at extra velocity u relative to us. To first order, that observer's CMB temperature map is T0(1 + ⟨vCMB + u, n⟩/c) and its count map is nbar(1 + K⟨vMat + u, n⟩/c), where K = 2 + x(1+α).

The result has two parts:
- For every u there is a direction n where the fractional CMB anisotropy is at least δ, or the fractional count anisotropy is at least δ.
- The single bound δ > 0 works for all observers. It depends only on the offset between the two rest frames.

So no choice of velocity makes both skies isotropic, or even nearly isotropic. Changing the observer cannot remove the anisotropy. The converse is also proved, as `reverse`: if a uniform gap like this exists, the two frames differ.

## How it follows from the hypothesis

1. `tempDev` and `countsDev`: the moving observer's fractional anisotropies are exactly ⟨vCMB + u, n⟩/c and K⟨vMat + u, n⟩/c.
2. By the hypothesis, d = vMat − vCMB ≠ 0, so ‖d‖ > 0. Then n = d/‖d‖ lies on the celestial sphere (`hmem`), and ⟨d, n⟩ = ‖d‖ (`hin`).
3. For any u, vMat + u = (vCMB + u) + d. So ⟨vMat + u, n⟩ = ⟨vCMB + u, n⟩ + ‖d‖ (`hb`). The two projections differ by a fixed amount whatever u is.
4. `split_real`: write a = ⟨vCMB + u, n⟩.
   - If |a| ≥ ‖d‖/2, the CMB anisotropy is at least δ.
   - Otherwise a + ‖d‖ > ‖d‖/2 > 0. Since K ≥ 2 (`eb_ge_two`), the count anisotropy K(a + ‖d‖)/c is at least δ.

## Why the hypothesis is needed

If vMat = vCMB, the observer with u = −vCMB sees both anisotropies vanish in every direction, so no positive δ can work. `needs` shows this for the world with vCMB = vMat = 0, using u = 0. `reverse` shows it for every world, using u = −vCMB.

```lean
/-- The Ellis–Baldwin amplification factor `2 + x(1+α)`. -/
def ebFactor (w : World) : ℝ := 2 + w.x * (1 + w.alpha)

/-- CMB temperature map seen by an observer moving with extra velocity `u` relative to us
(first order in v/c). For `u = 0` this is the world's own CMB map. -/
def boostTemp (w : World) (u : EuclideanSpace ℝ (Fin 3)) (n : S2) : ℝ :=
  w.T0 * (1 + @inner ℝ _ _ (w.vCMB + u) (n : EuclideanSpace ℝ (Fin 3)) / w.c)

/-- Source-count map seen by an observer moving with extra velocity `u` relative to us. -/
def boostCounts (w : World) (u : EuclideanSpace ℝ (Fin 3)) (n : S2) : ℝ :=
  w.nbar * (1 + ebFactor w * @inner ℝ _ _ (w.vMat + u) (n : EuclideanSpace ℝ (Fin 3)) / w.c)

/-- A single positive gap `δ` such that every observer, whatever its velocity, finds a
direction in which the CMB or the source counts deviate fractionally by at least `δ`. -/
def Result (w : World) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ u : EuclideanSpace ℝ (Fin 3), ∃ n : S2,
    δ ≤ |boostTemp w u n / w.T0 - 1| ∨ δ ≤ |boostCounts w u n / w.nbar - 1|
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match:** Result says there is a δ > 0 such that every boost u leaves some direction n where the fractional CMB or count anisotropy is at least δ. The English says the same: "no observer sees both skies isotropic, or even nearly isotropic, with a uniform gap." Two small points. The explicit δ = ‖d‖/(2c) belongs to the proof, not to Result, which only asserts that some δ exists. The `reverse` converse is a separate theorem. Neither adds anything false to the statement.
- **From wild: NO.** Under the model, Result is just a restatement of the Hypothesis. Both dipoles are linear in the observer's velocity, and a boost u shifts both by the same u. One boost cancels both dipoles exactly when vCMB = vMat. The authors prove `reverse` themselves, so Result ⇔ Hypothesis. That makes Result a reworded definition of "matter and the CMB do not share a rest frame", reached through a few lines of linear algebra (pick n along vMat − vCMB, then do a case split). It adds nothing physical:
  - It has nothing to say about dark energy or ΛCDM, which is the speculative part.
  - It does not say how large the anisotropy is for a realistic offset (around 10⁻³ at the observed excess).
  - It does not separate an intrinsic dipole from a kinematic one, or from systematics such as a mis-estimated x or α, or contamination near the Galactic plane. Those systematics are the real dispute between Secrest et al. and DESI 2026.
  - The model also wires "the frame where counts are isotropic" in as vMat by assumption. So the claim "some frame has isotropic counts but no frame has both skies isotropic" is the hypothesis itself, not a derived consequence.
- **Novelty: KNOWN.** The literature frames the Ellis–Baldwin test exactly this way. The count dipole is predicted to be [2 + x(1+α)]v/c from the CMB-inferred velocity. A mismatch means no common rest frame, which reads as intrinsic anisotropy if the CMB dipole is kinematic. My search found no paper stating the trivial "uniform δ over all boosts" form, but the content is the standard interpretation in Secrest et al. 2021/2022 and the later reviews.
- **Verdict:** not worth keeping. It is a tautological repackaging of the hypothesis inside the model.
- **Searches:** "Ellis Baldwin test quasar dipole CMB rest frame no single boost removes both dipoles Secrest".

Sources:
- [Secrest et al. 2020, arXiv:2009.14826](https://arxiv.org/pdf/2009.14826)
- [ar5iv version](https://ar5iv.labs.arxiv.org/html/2009.14826)
- [arXiv:2501.06450](https://arxiv.org/pdf/2501.06450v1)
- [arXiv:2511.00822](https://arxiv.org/pdf/2511.00822v1)
- [Testing the cosmological principle with quasars, arXiv:2606.00551](https://arxiv.org/pdf/2606.00551)
- [arXiv:2602.05700](https://arxiv.org/html/2602.05700v2)
- [arXiv:2206.05624](https://pdf.arxiv.org/pdf/2206.05624)
- [Theoretical systematics in the kinematic quasar dipole, arXiv:2212.04925](https://arxiv.org/pdf/2212.04925)
- [ORA Oxford](https://ora.ox.ac.uk/objects/uuid:b01c918d-2e87-4753-afd2-cd69bb86a302/files/s2n49t3905)
