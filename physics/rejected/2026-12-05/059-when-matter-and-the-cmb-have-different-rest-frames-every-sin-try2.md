# When matter and the CMB have different rest frames, every single-frame fit misses one of the two dipoles by a fixed minimum amount

- Hypothesis: #59 The cosmological principle is false ([file](../../hypotheses/059-the-cosmological-principle-is-false.md), [Lean](../../formal/H059.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [059-when-matter-and-the-cmb-have-different-rest-frames-every-sin-try2.lean](059-when-matter-and-the-cmb-have-different-rest-frames-every-sin-try2.lean)

## Result
Suppose an observer tries to explain both the CMB temperature map and the source-count map as pure kinematic dipoles from one trial velocity `u`. The CMB term uses `T0(1 + u·n/c)` and the counts term uses the Ellis–Baldwin form `nbar(1 + K u·n/c)`, with `K = 2 + x(1+α)`. Measure the misfit as a fraction of each map's own expected dipole response.

The result is that a single positive number ε exists such that, for **every** trial velocity `u`, some sky direction `n` has a fractional excess of at least ε in one of the two maps. The excess appears either in the CMB temperature or in the source counts, compared with what `u` predicts. No trial velocity can bring both misfits close to zero. The proof gives ε = ‖vMat − vCMB‖/(2c) explicitly, and this bound is the best possible because it is reached at the midpoint velocity.

So once the two frames differ, there is no "best observer velocity" that removes the anisotropy. The floor on the misfit does not depend on `u`. The converse also holds: if such a floor exists, the two frames differ.

## How it follows from the hypothesis
1. **Misfits are linear in the frame mismatch.** From the kinematic CMB law, the fractional CMB misfit for a trial velocity `u` equals `⟨vCMB − u, n⟩/c` (lemma `cmbMisfit_eq`). From the Ellis–Baldwin law, the source-count misfit divided by `nbar·K` equals `⟨vMat − u, n⟩/c` (lemma `countMisfit_eq`, which uses `K > 0`).
2. **The hypothesis gives a positive gap.** `vMat ≠ vCMB` gives `d := ‖vMat − vCMB‖ > 0`, so ε = d/(2c) > 0.
3. **The triangle inequality splits the gap.** For any `u`, `d ≤ ‖vMat − u‖ + ‖vCMB − u‖`. So at least one of `‖vCMB − u‖` and `‖vMat − u‖` is at least `d/2`, and that vector is not zero.
4. **Point along the larger mismatch.** For any nonzero vector `a`, the direction `n = a/‖a‖` lies on the sphere and gives `⟨a, n⟩ = ‖a‖` (lemma `exists_dir`). Choosing `n` this way makes the matching misfit at least `(d/2)/c = ε`.
5. **Converse.** If `vMat = vCMB`, the trial velocity `u = vCMB` makes both misfits zero in every direction. Then no ε > 0 can work (`reverse`).

## Why the hypothesis is needed
Take the world with `vCMB = vMat = 0`. With the trial velocity `u = 0`, both misfits are exactly zero in every direction, so no positive ε exists (`needs`). More generally, `reverse` shows the Result fails in every world where the two frames coincide. The uniform floor on the misfit therefore comes entirely from the claim that matter and the CMB do not share a rest frame.

```lean
/-- Shorthand for 3-dimensional Euclidean space. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The Ellis–Baldwin amplification factor `2 + x(1+α)`. -/
def Kfactor (w : World) : ℝ := 2 + w.x * (1 + w.alpha)

/-- Fractional misfit of the CMB map against a kinematic dipole from trial velocity `u`. -/
def cmbMisfit (w : World) (u : E3) (n : S2) : ℝ :=
  (w.cmbTemp n - w.T0 * (1 + @inner ℝ _ _ u (n : E3) / w.c)) / w.T0

/-- Misfit of the source counts against the Ellis–Baldwin dipole from the same trial
velocity `u`, normalised by `nbar` times the amplification factor. -/
def countMisfit (w : World) (u : E3) (n : S2) : ℝ :=
  (w.counts n - w.nbar * (1 + Kfactor w * @inner ℝ _ _ u (n : E3) / w.c)) /
    (w.nbar * Kfactor w)

/-- No single observer velocity fits both skies: there is a uniform positive floor ε
such that every trial velocity leaves an excess of at least ε, in some direction,
in the CMB map or in the source counts. -/
def Result (w : World) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ u : E3, ∃ n : S2, ε ≤ cmbMisfit w u n ∨ ε ≤ countMisfit w u n
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English says more than `Result` states. `Result` only says some ε > 0 exists such that, for every u, one of the two misfits is at least ε in some direction. The English adds three things that are not in `Result`:
  - ε = ‖vMat − vCMB‖/(2c) exactly.
  - That value is the best possible, reached at the midpoint velocity.
  - The converse holds.
  The optimality and converse claims are probably true, and a `reverse` lemma is mentioned. But they are not part of the proposition, so the English goes beyond what was certified.
- **FROM_WILD:** The modelling assumptions force each misfit to be exactly linear: cmbMisfit = ⟨vCMB − u, n⟩/c and countMisfit = ⟨vMat − u, n⟩/c. So `Result` just says that two distinct points in ℝ³ can't both be within d/2 of a single point u. That is the triangle inequality. With the converse, `Result` is equivalent to `vMat ≠ vCMB` inside this model, so it restates the hypothesis rather than deriving a consequence from it. Nothing about anisotropy, dark energy or physics beyond first-order Doppler aberration is used. The Ellis–Baldwin factor K cancels out through the normalisation, so even the physics of the source counts plays no role.
- **NOVELTY:** Comparing the observer's velocity inferred from the source-count dipole with the one inferred from the CMB dipole is the Ellis–Baldwin test itself (Ellis & Baldwin 1984). Secrest et al. 2021, the radio-dipole studies and the DESI DR1 quasar-dipole analysis all frame the question as "the matter rest frame vs the CMB rest frame." The statement that no single velocity fits both when they differ is the premise of that test, not a new result.
- **Verdict:** Not worth keeping. It is a tautological restatement of the hypothesis in a linear model, and the English overstates it.

Sources:
- [Secrest et al., A Test of the Cosmological Principle with Quasars (arXiv:2009.14826)](https://arxiv.org/pdf/2009.14826)
- [ar5iv version of 2009.14826](https://ar5iv.labs.arxiv.org/html/2009.14826)
- [Testing the cosmological principle with quasars (arXiv:2606.00551)](https://arxiv.org/pdf/2606.00551)
- [CatWISE2020 quasar dipole reassessment (arXiv:2511.00822)](https://arxiv.org/pdf/2511.00822)
- [arXiv:2501.06450](https://arxiv.org/pdf/2501.06450v1)
- [arXiv:2206.05624](https://pdf.arxiv.org/pdf/2206.05624)
- [ORA Oxford record](https://ora.ox.ac.uk/objects/uuid:b01c918d-2e87-4753-afd2-cd69bb86a302/files/s2n49t3905)
- [INSPIRE file](https://inspirehep.net/files/0b9ae4ada9dccee97e34a1721c34f12e)
