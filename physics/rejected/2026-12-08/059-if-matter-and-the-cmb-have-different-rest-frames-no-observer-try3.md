# If matter and the CMB have different rest frames, no observer frame makes both skies nearly isotropic

- Hypothesis: #59 The cosmological principle is false ([file](../../hypotheses/059-the-cosmological-principle-is-false.md), [Lean](../../formal/H059.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [059-if-matter-and-the-cmb-have-different-rest-frames-no-observer-try3.lean](059-if-matter-and-the-cmb-have-different-rest-frames-no-observer-try3.lean)

## Result
Let A = 2 + x(1+α) be the Ellis–Baldwin amplification factor. Suppose an observer picks any trial velocity u and removes the dipole that a boost u would produce: ⟨u,n⟩/c from the CMB map, and A⟨u,n⟩/c from the count map. Then there is a fixed δ > 0, the same for every u, with this property: in some sky direction n, either the corrected CMB temperature anisotropy has size at least δ, or the corrected count anisotropy has size at least Aδ. So no rest frame exists in which both maps are isotropic, and no frame even makes both nearly isotropic. The floor is δ = ‖v_Mat − v_CMB‖/(2c). This is half the separation between the two frames, and it holds no matter which frame is tried.

## How it follows from the hypothesis
1. Unit-direction lemma: for any nonzero vector w, the direction n = w/‖w‖ lies on the celestial sphere and satisfies ⟨w,n⟩ = ‖w‖.
2. By the hypothesis, Δ = v_Mat − v_CMB ≠ 0, so ‖Δ‖ > 0. Set δ = ‖Δ‖/(2c) > 0.
3. Fix any trial velocity u. The triangle inequality gives ‖Δ‖ ≤ ‖v_Mat − u‖ + ‖v_CMB − u‖. So at least one of the two residual velocities has norm ≥ ‖Δ‖/2. In particular, that residual velocity is nonzero.
4. Case ‖v_CMB − u‖ ≥ ‖Δ‖/2. The kinematic CMB law gives T(n)/T0 − 1 − ⟨u,n⟩/c = ⟨v_CMB − u, n⟩/c. Take n along v_CMB − u. Then this equals ‖v_CMB − u‖/c ≥ δ.
5. Otherwise ‖v_Mat − u‖ ≥ ‖Δ‖/2. The Ellis–Baldwin law gives N(n)/n̄ − 1 − A⟨u,n⟩/c = A⟨v_Mat − u, n⟩/c. Take n along v_Mat − u. Then this equals A‖v_Mat − u‖/c ≥ Aδ, since A > 0.

## Why the hypothesis is needed
Take the world where both velocities are zero. Then for u = 0 both corrected maps are exactly zero in every direction. So for any proposed δ > 0, neither residual reaches δ, and Result fails (`needs`). Positivity of the floor comes entirely from the separation between the matter frame and the CMB frame. When the frames coincide, the floor is zero.

```lean
/-- Ellis–Baldwin amplification factor `2 + x(1+α)`. -/
def ebAmp (w : World) : ℝ := 2 + w.x * (1 + w.alpha)

/-- There is a uniform floor `δ > 0`: whatever trial velocity `u` is used to remove a kinematic
dipole from both maps, some direction keeps a CMB residual of size at least `δ` or a count
residual of size at least `ebAmp w * δ`. -/
def Result (w : World) : Prop :=
  ∃ δ > 0, ∀ u : EuclideanSpace ℝ (Fin 3), ∃ n : S2,
    δ ≤ |w.cmbTemp n / w.T0 - 1
          - @inner ℝ _ _ u (n : EuclideanSpace ℝ (Fin 3)) / w.c| ∨
    ebAmp w * δ ≤ |w.counts n / w.nbar - 1
          - ebAmp w * @inner ℝ _ _ u (n : EuclideanSpace ℝ (Fin 3)) / w.c|
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The headline English claim agrees with Result: there is a uniform δ > 0, and for every trial u some direction has either a CMB residual ≥ δ or a count residual ≥ Aδ. The specific floor δ = ‖Δ‖/(2c) appears only in the English. Result states just that some δ exists, so that value is a proof witness and not part of the formal statement. I count this as a small overstatement, not a mismatch. A strict reader could mark it NO for that reason.
- **FROM_WILD:** NO. Once the two linear dipole models are assumed, Result is just a restatement of vMat ≠ vCMB. With residuals ⟨v_CMB − u, n⟩/c and A⟨v_Mat − u, n⟩/c, "no single u nearly cancels both" follows from the triangle inequality: one vector u cannot be close to two distinct vectors at once. The only physics used is that the inequality is assumed; the proof never touches anisotropy, dark energy or the large-scale structure of the universe. Apart from the uniform-δ quantifier, which takes one line, Result is equivalent to the hypothesis. The `needs` counterexample only shows the two sides are equivalent, and that is the sign of a tautology. A dipole mismatch is also not the same thing as the cosmological principle failing. It could come from systematics, clustering, or a wrong x or α, so the Lean hypothesis is a modelling inequality, not "a special direction in the universe."
- **NOVELTY:** KNOWN. "No one frame removes both dipoles when the frames differ" is the logic of the Ellis–Baldwin (1984) test itself. That test compares the matter-frame dipole with the CMB-frame dipole, and Secrest et al. and the DESI DR1 follow-ups apply it directly. Nothing new here.
- **Verdict:** Not worth keeping. It is a trivially true linear-algebra repackaging of the hypothesis.
- **Search run:** "Ellis Baldwin test quasar dipole matter rest frame CMB rest frame mismatch Secrest 2021". Sources:
  - [arXiv 2009.14826](https://arxiv.org/abs/2009.14826)
  - [ar5iv 2009.14826](https://ar5iv.labs.arxiv.org/html/2009.14826)
  - [arXiv 2405.09762](https://arxiv.org/html/2405.09762v2)
  - [arXiv 2511.00822](https://arxiv.org/pdf/2511.00822)
  - [arXiv 2606.00551](https://arxiv.org/pdf/2606.00551)
  - [arXiv 2206.05624](https://pdf.arxiv.org/pdf/2206.05624)
  - [CERN slides: The Dipole Problem in Cosmology](https://indico.cern.ch/event/1303342/contributions/5481813/attachments/2712558/4710500/The%20Dipole%20Problem%20in%20Cosmology.pdf)
  - [ORA Oxford](https://ora.ox.ac.uk/objects/uuid:28ed9d59-98eb-4bcd-82ac-ebac079567cf/files/rvh53wz25g)
