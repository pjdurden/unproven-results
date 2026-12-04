# No observer, at any velocity, sees both the CMB and the source counts nearly isotropic

- Hypothesis: #59 The cosmological principle is false ([file](../../hypotheses/059-the-cosmological-principle-is-false.md), [Lean](../../formal/H059.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [059-no-observer-at-any-velocity-sees-both-the-cmb-and-the-source-try3.lean](059-no-observer-at-any-velocity-sees-both-the-cmb-and-the-source-try3.lean)

## Result
Take a World and an observer moving at velocity `u` relative to the reference observer, to first order in v/c. This observer removes the kinematic dipole caused by `u` from both maps. Their fractional CMB anisotropy is `cmbFrac w u n` and their fractional source-count anisotropy is `countFrac w u n`.

`Result w` says that there is one fixed `ε > 0` that works for every observer velocity `u`: in some sky direction `n`, either the CMB fractional anisotropy or the count fractional anisotropy has size at least `ε`. So no choice of frame makes both skies isotropic, or even close to isotropic. The proof gives an explicit floor:

ε = K ‖v_Mat − v_CMB‖ / ((K+1) c), where K = 2 + x(1+α) is the Ellis–Baldwin amplification factor.

The same `ε` covers every observer. A frame that is "almost" common to both maps does not exist.

## How it follows from the hypothesis
1. **Boosted maps (`cmbFrac_eq`, `countFrac_eq`).** Using the kinematic CMB formula and the Ellis–Baldwin formula, an observer at velocity `u` sees a CMB anisotropy of ⟨v_CMB − u, n⟩/c and a count anisotropy of K⟨v_Mat − u, n⟩/c.
2. **Aligned direction (`exists_aligned`).** For every vector `a` there is a direction `n` on the sphere with ⟨a, n⟩ = ‖a‖. If `a ≠ 0`, take `n = a/‖a‖`. If `a = 0`, any basis vector works. So in the best direction, an anisotropy equals the full norm of the relative velocity.
3. **Nonzero mismatch.** The hypothesis v_Mat ≠ v_CMB gives d = ‖v_Mat − v_CMB‖ > 0, so ε > 0.
4. **Triangle inequality.** For every `u`, d ≤ ‖v_Mat − u‖ + ‖v_CMB − u‖.
5. **Balancing split.** There are two cases:
   - If ‖v_CMB − u‖ ≥ Kd/(K+1), the CMB anisotropy along the aligned direction is at least ε.
   - Otherwise, step 4 forces ‖v_Mat − u‖ > d/(K+1). Then the count anisotropy along its aligned direction is K‖v_Mat − u‖/c ≥ ε. This step clears the denominators (K+1) and uses `nlinarith` on the triangle inequality scaled by K(K+1).
6. **Reverse.** If the two frames coincided, the observer at `u = v_CMB` would see both anisotropies vanish in every direction, so no positive `ε` could exist. Result is therefore equivalent to the Hypothesis.

## Why the hypothesis is needed
In the world `mkWorld 0 0`, matter and the CMB share a rest frame. The observer at `u = 0` sees zero anisotropy in both maps in every direction, so no `ε > 0` works and Result fails (`needs`). The `reverse` theorem shows more: within this model, Result holds exactly when the two rest frames differ.

```lean
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Ellis–Baldwin amplification factor 2 + x(1+α). -/
def ebK (w : World) : ℝ := 2 + w.x * (1 + w.alpha)

/-- Fractional CMB temperature anisotropy in direction `n` seen by an observer moving with
velocity `u` relative to the reference observer (first order in v/c). -/
def cmbFrac (w : World) (u : E3) (n : S2) : ℝ :=
  (w.cmbTemp n - w.T0 * @inner ℝ _ _ u (n : E3) / w.c) / w.T0 - 1

/-- Fractional source-count anisotropy in direction `n` seen by the same boosted observer. -/
def countFrac (w : World) (u : E3) (n : S2) : ℝ :=
  (w.counts n - w.nbar * ebK w * @inner ℝ _ _ u (n : E3) / w.c) / w.nbar - 1

/-- A uniform anisotropy floor: one ε > 0 such that every observer, at every velocity,
sees an anisotropy of at least ε in the CMB or in the source counts in some direction. -/
def Result (w : World) : Prop :=
  ∃ ε > 0, ∀ u : E3, ∃ n : S2, ε ≤ |cmbFrac w u n| ∨ ε ≤ |countFrac w u n|
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English matches `Result`: a single fixed ε > 0 such that, for every u, some direction n gives |cmbFrac| ≥ ε or |countFrac| ≥ ε. Two small points. First, u ranges over all of ℝ³ with no ‖u‖ < c bound. That is harmless here, because both maps are linear and only first order in v/c. Second, the explicit ε formula and the claim that the two statements are equivalent describe the proof, not `Result`. The English labels them that way, so this is not an overclaim.
- **From wild: no.** In this model `Result` is just the Hypothesis said another way. The writeup admits this through `reverse`: Result ⇔ vMat ≠ vCMB. Once the modelling assumptions fix both maps as pure dipoles, ⟨vCMB − u, n⟩/c and K⟨vMat − u, n⟩/c, the rest is linear algebra plus the triangle inequality. No single u can cancel two dipoles that point to different velocities, and the uniform ε comes free from finite dimension and linearity. The physics content is all in the structure fields `cmb_kinematic` and `counts_ellisBaldwin`, which assume purely kinematic dipoles with no clustering or intrinsic dipole. Without the wild claim, `Result` cannot be derived. That doesn't make the step deep: within the model the claim and `Result` are the same statement.
- **Novelty: known.** The idea that "no frame makes both the CMB and the source counts isotropic" is exactly what the Ellis–Baldwin test (1984) checks. It is also the standard reading of the Secrest et al. result: the matter dipole is about 2.7 times the kinematic prediction, so the rest frames disagree. The uniform ε is only a quantitative way of saying the same thing. Nothing new about the physics is learned.
- **Verdict.** Not worth keeping. It is a tautological restatement of the hypothesis inside a toy model whose assumptions do all the work.
- **Search:** "Ellis Baldwin test no frame in which both CMB and quasar number counts are isotropic".

Sources:
- [The Ellis–Baldwin test (Secrest review, PMC)](https://www.ncbi.nlm.nih.gov/pmc/articles/PMC11821290/)
- [arXiv:2212.07733 – CatWISE Bayesian number-count dipole](https://arxiv.org/pdf/2212.07733)
- [arXiv:2404.07929](https://arxiv.org/pdf/2404.07929v2)
- [arXiv:2511.00822 – CatWISE2020 dipole reassessment](https://arxiv.org/abs/2511.00822v1)
- [arXiv:2212.04925](https://arxiv.org/pdf/2212.04925v1)
