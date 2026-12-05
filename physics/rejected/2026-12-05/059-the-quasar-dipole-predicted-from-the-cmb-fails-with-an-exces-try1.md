# The quasar dipole predicted from the CMB fails, with an excess in one direction and a deficit in the opposite one

- Hypothesis: #59 The cosmological principle is false ([file](../../hypotheses/059-the-cosmological-principle-is-false.md), [Lean](../../formal/H059.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [059-the-quasar-dipole-predicted-from-the-cmb-fails-with-an-exces-try1.lean](059-the-quasar-dipole-predicted-from-the-cmb-fails-with-an-exces-try1.lean)

## Result
Take the kinematic CMB temperature map and use it to predict the source counts, as a test of the standard model would. Each direction's fractional temperature excess `T(n)/T0 - 1` is multiplied by the Ellis–Baldwin factor `2 + x(1+α)`, which gives `nbar (1 + (2 + x(1+α)) (T(n)/T0 - 1))`. Call the observed counts minus this prediction the residual.

The Result says that some pair of antipodal directions n and -n exists where the residual is strictly positive at n and strictly negative at -n. So the counts are not just different from what the CMB predicts. The sky holds a real excess along one axis and a matching deficit in the opposite direction. That is a preferred direction which the CMB dipole cannot account for.

## How it follows from the hypothesis
1. **The residual is a pure dipole along the relative velocity.** Substitute the kinematic CMB law and the Ellis–Baldwin law into the residual. The `T0` cancels and the monopoles cancel. What remains is
   `residual(n) = nbar (2 + x(1+α)) ⟨vMat - vCMB, n⟩ / c`
   (lemma `residual_eq`).
2. **The hypothesis makes the relative velocity nonzero.** Let `u = vMat - vCMB`. The Hypothesis `vMat ≠ vCMB` gives `u ≠ 0`, so `‖u‖ > 0`.
3. **Build a unit direction from u.** `n = u/‖u‖` has norm 1, so it lies on the celestial sphere. So does `-n`.
4. **Compute the projections.** `⟨u, n⟩ = ‖u‖⁻¹ ‖u‖² = ‖u‖`, and `⟨u, -n⟩ = -‖u‖`.
5. **Check the signs.** From `x > 0` and `α > 0` we get `2 + x(1+α) > 0`. We also have `nbar > 0` and `c > 0`. So the residual at n is a product of positive factors divided by a positive number, which is positive. At `-n` the residual is the negative of that, so it is negative.

## Why the hypothesis is needed
If matter and the CMB share a rest frame, the residual is zero in every direction, so the Result fails. `needs` shows this for the world built with `vCMB = vMat = 0`. The converse also holds (`reverse`). If the residual is positive anywhere, then `vMat ≠ vCMB`, because otherwise step 1 makes the residual vanish everywhere. So the Result is equivalent to the hypothesis, given the two first-order dipole laws.

```lean
/-- Observed counts minus the counts predicted from the CMB temperature map
via the Ellis–Baldwin factor. -/
def residual (w : World) (n : S2) : ℝ :=
  w.counts n - w.nbar * (1 + (2 + w.x * (1 + w.alpha)) * (w.cmbTemp n / w.T0 - 1))

/-- There is an antipodal pair of directions with an excess of sources over the
CMB-based prediction along one and a deficit along the other. -/
def Result (w : World) : Prop :=
  ∃ n m : S2, (m : EuclideanSpace ℝ (Fin 3)) = -(n : EuclideanSpace ℝ (Fin 3)) ∧
    0 < residual w n ∧ residual w m < 0
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English says what the Result says: there are antipodal directions n and −n where the counts minus the CMB-based Ellis–Baldwin prediction are positive at n and negative at −n. Two small overreaches, which I don't count against it:
  - The word "matching" deficit suggests equal size. The Result only says the residual is negative at −n. (In the model it is in fact exactly equal and opposite, but the Result doesn't state that.)
  - The title says "quasar dipole," but the Lean `counts` stands for any population of sources.
  The Result claims nothing beyond the hypothesis.
- **FROM_WILD.** This is a restatement of the hypothesis. Under the two assumed first-order dipole laws (kinematic CMB and Ellis–Baldwin counts), the residual works out to `nbar·(2+x(1+α))·⟨vMat−vCMB, n⟩/c`. That is just a linear function of the velocity difference. A linear function on the sphere takes opposite signs at some antipodal pair exactly when its vector is nonzero. So "Result ⇔ vMat ≠ vCMB" holds by definition of the model plus one line of algebra, and the write-up says so itself ("the Result is equivalent to the hypothesis"). The proof adds no physics. It moves the hypothesis from velocity space to the sky. Nothing new is derived from the wild part: no new observable and no consequence for dark energy or cosmological fitting.
- **NOVELTY.** "The observed counts dipole minus the kinematic expectation from the CMB is nonzero, with an excess along one axis" is the definition of the Ellis–Baldwin test. It is the very claim of Secrest et al. 2021, which found an amplitude more than twice the expected value, rejected at 4.9σ. The 2025 Secrest et al. review covers the same test. Later work disputes the evidence (Bashir et al. 2025 revise the excess to 3.63σ, and a DESI DR1 analysis finds agreement with the kinematic dipole), but the logical implication is long known.
- Search run: "Ellis-Baldwin test quasar dipole excess over CMB kinematic expectation Secrest".
- **Verdict:** don't keep it. It is a tautological recasting of the Ellis–Baldwin test.

Sources:
- [Secrest et al., A Test of the Cosmological Principle with Quasars (arXiv:2009.14826)](https://arxiv.org/pdf/2009.14826)
- [Secrest et al., Forty years of the Ellis–Baldwin test (arXiv:2501.06450)](https://arxiv.org/pdf/2501.06450v1)
- [CatWISE2020 quasar dipole reassessment (arXiv:2511.00822)](https://arxiv.org/pdf/2511.00822)
- [Clustering properties of CatWISE2020 and the dipole anomaly (arXiv:2510.23769)](https://arxiv.org/pdf/2510.23769)
- [Testing the cosmological principle with quasars (arXiv:2606.00551)](https://arxiv.org/pdf/2606.00551)
- [A Challenge to the Standard Cosmological Model (arXiv:2206.05624)](https://arxiv.org/pdf/2206.05624)
