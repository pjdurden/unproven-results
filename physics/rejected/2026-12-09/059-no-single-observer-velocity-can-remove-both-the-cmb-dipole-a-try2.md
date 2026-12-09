# No single observer velocity can remove both the CMB dipole and the source-count dipole

- Hypothesis: #59 The cosmological principle is false ([file](../../hypotheses/059-the-cosmological-principle-is-false.md), [Lean](../../formal/H059.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [059-no-single-observer-velocity-can-remove-both-the-cmb-dipole-a-try2.lean](059-no-single-observer-velocity-can-remove-both-the-cmb-dipole-a-try2.lean)

## Result

Pick any trial observer velocity u. Remove its kinematic Doppler dipole from the CMB temperature map. Remove its Ellis–Baldwin dipole from the source-count map. Under the hypothesis, there is a fixed amount ε > 0 such that, whatever u is, some direction n on the sky still shows a leftover anisotropy of at least ε in one of the two maps. You cannot tune the velocity to make both skies isotropic. You also cannot make the leftover anisotropy arbitrarily small. The proof gives the floor explicitly as ε = ‖v_Mat − v_CMB‖/(2c).

## How it follows from the hypothesis

1. **Residual temperature map (`dT_eq`).** Cancel T0 and use linearity of the inner product. After removing the dipole of a trial velocity u, the CMB map equals ⟨v_CMB − u, n⟩/c in every direction n.
2. **Residual count map (`dN_eq`).** In the same way, after removing u's Ellis–Baldwin dipole, the count map equals K⟨v_Mat − u, n⟩/c, where K = 2 + x(1+α).
3. **A direction that attains the full amplitude (`exists_dir`).** For any nonzero vector a, the unit vector n = a/‖a‖ lies on the sky sphere and gives ⟨a, n⟩ = ‖a‖.
4. **Setting the floor.** The hypothesis v_Mat ≠ v_CMB gives D = ‖v_Mat − v_CMB‖ > 0. Take ε = D/(2c).
5. **Splitting the mismatch between the two maps.** Write v_Mat − v_CMB = (v_Mat − u) − (v_CMB − u). The triangle inequality gives D ≤ ‖v_CMB − u‖ + ‖v_Mat − u‖, so at least one of the two terms is at least D/2. Both are nonzero in that case, because D/2 > 0.
6. **If the CMB term is at least D/2,** point n along v_CMB − u. Then |dT| = ‖v_CMB − u‖/c ≥ ε.
7. **Otherwise the count term is at least D/2.** Point n along v_Mat − u. Since x > 0 and α > 0, K ≥ 1, so |dN| = K‖v_Mat − u‖/c ≥ ε.

## Why the hypothesis is needed

Take the world where both frames coincide, with v_CMB = v_Mat = 0. Choosing u = 0 makes both residual maps exactly zero in every direction. No ε > 0 can then work, so Result fails (`needs`). When the frames agree, one choice of velocity makes the whole sky isotropic in both maps. The uniform floor exists only because matter and the CMB have different rest frames.

```lean
/-- Fractional CMB temperature anisotropy left after removing the kinematic Doppler
dipole of a trial observer velocity `u`. -/
def dT (w : World) (u : EuclideanSpace ℝ (Fin 3)) (n : S2) : ℝ :=
  w.cmbTemp n / w.T0 - 1 - @inner ℝ _ _ u (n : EuclideanSpace ℝ (Fin 3)) / w.c

/-- Fractional source-count anisotropy left after removing the Ellis–Baldwin dipole of a
trial observer velocity `u`. -/
def dN (w : World) (u : EuclideanSpace ℝ (Fin 3)) (n : S2) : ℝ :=
  w.counts n / w.nbar - 1
    - (2 + w.x * (1 + w.alpha)) * @inner ℝ _ _ u (n : EuclideanSpace ℝ (Fin 3)) / w.c

/-- There is a uniform floor `ε > 0`: for every trial observer velocity, some direction
retains a CMB or number-count anisotropy of size at least `ε`. -/
def Result (w : World) : Prop :=
  ∃ ε > 0, ∀ u : EuclideanSpace ℝ (Fin 3), ∃ n : S2, ε ≤ |dT w u n| ∨ ε ≤ |dN w u n|
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match:** The English text says the same thing as `Result`: there is a uniform ε > 0, and for every trial velocity u some direction keeps a CMB residual or a count residual of at least ε. Two parts of the text go beyond `Result`, but both describe the proof, not the claim: the explicit floor ε = ‖v_Mat − v_CMB‖/(2c) and the "why needed" section (`needs`). Neither makes the claim stronger, so I accept the match. A strict reading could fault the "proof gives ε explicitly" line, because `Result` only states that some ε exists.
- **From the wild part:** No. In Lean, the hypothesis is just the inequality `vMat ≠ vCMB` between two vectors. Everything else comes from the modelling assumptions: the `World` structure writes both maps as exact linear dipoles in two given velocities. Under that, `Result` is plain linear algebra. Two distinct vectors can't both equal u, and the triangle inequality gives the D/2 split. Nothing about anisotropy, a special direction, or the collapse of dark energy enters the argument. `Result` is basically the hypothesis restated in a quantitative way, "the two dipoles don't share a velocity, so one velocity can't cancel both". It even holds for physically tiny or trivial mismatches. The observational content that makes the claim wild is the size of the excess, its significance, and whether the CMB dipole is purely kinematic. None of that is modelled. The Lean "hypothesis" holds generically, and the wild claim is that it holds in our universe. The theorem doesn't touch that.
- **Novelty:** This is the founding logic of the Ellis–Baldwin test as Secrest et al. use it. If the number-count dipole needs a velocity different from the one in the CMB's kinematic dipole, then the two rest frames disagree. That is the reasoning behind "rejecting the exclusively kinematic interpretation". The 2022 follow-up makes it explicit by boosting to the CMB frame and finding a leftover intrinsic matter dipole. The uniform ε floor is a trivial strengthening and adds nothing new. Later reassessments (3.6σ, and the DESI DR1 result consistent with the kinematic interpretation) concern the empirical premise, not this implication.
- **Verdict:** Not worth keeping. It's a correct but decorative restatement of known reasoning.
- **Searches:** I ran one search on the Secrest quasar dipole, its kinematic interpretation, the CMB and matter rest frames, and the Ellis–Baldwin test.

Sources:
- [Secrest et al. 2020, A Test of the Cosmological Principle with Quasars](https://arxiv.org/pdf/2009.14826)
- [Secrest et al. 2022, radio galaxies and quasars](https://pdf.arxiv.org/pdf/2206.05624)
- [The CatWISE2020 Quasar dipole: A Reassessment of the Cosmic Dipole Anomaly (2025)](https://arxiv.org/pdf/2511.00822)
- [arXiv:2501.06450](https://arxiv.org/pdf/2501.06450v1)
- [Testing the cosmological principle with quasars (2026)](https://arxiv.org/pdf/2606.00551)
- [ar5iv version of 2009.14826](https://ar5iv.arxiv.org/html/2009.14826)
- [Oxford ORA, related paper](https://ora.ox.ac.uk/objects/uuid:b01c918d-2e87-4753-afd2-cd69bb86a302/files/s2n49t3905)
