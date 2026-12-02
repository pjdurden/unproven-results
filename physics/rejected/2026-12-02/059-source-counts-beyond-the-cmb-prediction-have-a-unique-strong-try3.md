# Source counts beyond the CMB prediction have a unique strongest direction and a unique antipodal weakest direction

- Hypothesis: #59 The cosmological principle is false ([file](../../hypotheses/059-the-cosmological-principle-is-false.md), [Lean](../../formal/H059.lean))
- Date: 2026-12-02
- Status: REJECTED
- Lean: [059-source-counts-beyond-the-cmb-prediction-have-a-unique-strong-try3.lean](059-source-counts-beyond-the-cmb-prediction-have-a-unique-strong-try3.lean)

## Result

Compare the fractional excess of source counts in direction n with the excess the Ellis–Baldwin formula would predict from the CMB temperature map if matter were at rest in the CMB frame. The difference is the residual r(n). The result says r has a definite axis: there is a direction n0 with:

- r(n0) > 0,
- r(n) < r(n0) for every other direction n, so the maximum is attained only at n0,
- r(n) > -r(n0) for every direction n other than -n0, so nowhere else on the sky does r reach the floor -r(n0).

Under the hypothesis, the whole sky singles out one axis, ±n0. The direction n0 is fixed by the data alone. Without the hypothesis no such direction exists.

## How it follows from the hypothesis

1. (`residual_eq`) The modelling laws give counts/n̄ - 1 = A⟨v_Mat, n⟩/c and T/T0 - 1 = ⟨v_CMB, n⟩/c, where A = 2 + x(1+α). So r(n) = (A/c)⟨d, n⟩ with d = v_Mat - v_CMB.
2. (`ampEB_pos`) A > 0 because x, α > 0. So the prefactor k = A/c is positive.
3. (Hypothesis) v_Mat ≠ v_CMB gives d ≠ 0 and ‖d‖ > 0. So u = d/‖d‖ is a unit vector, a genuine point n0 of the celestial sphere, and r(n0) = k‖d‖ > 0.
4. (`inner_lt_of_ne`) Take a unit vector m ≠ u. Then 0 < ‖m - u‖² = 2 - 2⟨m, u⟩, so ⟨m, u⟩ < 1. This is the same as ⟨d, m⟩ < ‖d‖. This strict Cauchy–Schwarz step is where uniqueness comes from.
5. Applying step 4 with m = n gives r(n) < r(n0) for every n ≠ n0.
6. Applying step 4 with m = -n (allowed whenever n ≠ -n0) gives -⟨d, n⟩ < ‖d‖. Multiplying by k gives r(n) > -r(n0).

## Why the hypothesis is needed

If v_Mat = v_CMB, then r is identically zero on the sky (`residual_zero_of_eq`). There is then no positive maximum and no special direction: every point ties. The world `mkWorld 0 0` is of this kind, so the Result fails there (`needs`). The converse also holds (`reverse`): a positive residual anywhere forces v_Mat ≠ v_CMB. So the Result is equivalent to the hypothesis inside this first-order model. The model assumes ideal, noise-free, full-sky counts with no clustering dipole.

```lean
/-- Ellis–Baldwin amplification factor `2 + x(1+α)`. -/
def ampEB (w : World) : ℝ := 2 + w.x * (1 + w.alpha)

/-- Fractional count excess in direction `n`, minus the excess predicted by the Ellis–Baldwin
formula from the CMB temperature map if matter were at rest in the CMB frame. -/
def residual (w : World) (n : S2) : ℝ :=
  (w.counts n / w.nbar - 1) - ampEB w * (w.cmbTemp n / w.T0 - 1)

/-- The residual has a unique strict maximum `n0` with positive value, and it reaches no
value as low as `-residual n0` except possibly at the antipode `-n0`. -/
def Result (w : World) : Prop :=
  ∃ n0 : S2, 0 < residual w n0 ∧
    (∀ n : S2, n ≠ n0 → residual w n < residual w n0) ∧
    (∀ n : S2, (n : EuclideanSpace ℝ (Fin 3)) ≠ -(n0 : EuclideanSpace ℝ (Fin 3)) →
      -residual w n0 < residual w n)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English claims more than Result states.
  - The title says there is "a unique antipodal weakest direction." Result never says r reaches its minimum at −n0. It only says that no other point reaches −r(n0). The math happens to imply r(−n0) = −r(n0), but the Lean statement doesn't contain that claim.
  - "The direction n0 is fixed by the data alone" doesn't appear in Result.
  - "Without the hypothesis no such direction exists" depends on the separate `needs` and `reverse` lemmas. It is not part of Result.
- **FROM_WILD.** By the modelling laws, the residual is r(n) = (A/c)⟨vMat − vCMB, n⟩ with A > 0. The hypothesis only supplies d = vMat − vCMB ≠ 0. Result then says that a nonzero linear function on S² has a unique strict maximum at d/‖d‖ and its antipodal reflection. That is the equality case of Cauchy–Schwarz, which is textbook mathematics. Within this model, the claim that Result is equivalent to the hypothesis just means "the residual is a nonzero dipole" restated. None of the physics is used: the cosmological principle, dark energy and the observed ~5σ excess all play no part. The hypothesis is only used to supply a nonzero vector.
- **NOVELTY.** The Ellis–Baldwin test already defines the comparison. The amplitude is D = [2 + x(1+α)]v/c. A mismatch between the number-count dipole and the CMB dipole is exactly a residual dipole with a single axis. Secrest et al. report that direction as about 27° from the CMB dipole. Every dipole analysis in this literature already takes the existence and uniqueness of the residual's axis for granted.
- **Searches.** I ran one search: "Ellis Baldwin test quasar dipole direction CMB dipole matter rest frame Secrest 2021". Sources:
  - [Secrest et al. 2021, arXiv:2009.14826](https://arxiv.org/pdf/2009.14826)
  - [A Challenge to the Standard Cosmological Model, arXiv:2206.05624](https://arxiv.org/pdf/2206.05624)
  - [Forty years of the Ellis–Baldwin test, arXiv:2501.06450](https://arxiv.org/pdf/2501.06450v1)
  - [CatWISE2020 quasar dipole reassessment, arXiv:2511.00822](https://arxiv.org/html/2511.00822v1)
  - [Testing the cosmological principle with quasars, arXiv:2606.00551](https://arxiv.org/pdf/2606.00551)
- **Verdict.** Not worth keeping. It is a trivial geometric consequence of d ≠ 0 and adds no physics.
