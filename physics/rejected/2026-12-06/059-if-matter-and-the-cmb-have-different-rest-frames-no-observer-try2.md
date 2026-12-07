# If matter and the CMB have different rest frames, no observer at any velocity can see an isotropic universe

- Hypothesis: #59 The cosmological principle is false ([file](../../hypotheses/059-the-cosmological-principle-is-false.md), [Lean](../../formal/H059.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [059-if-matter-and-the-cmb-have-different-rest-frames-no-observer-try2.lean](059-if-matter-and-the-cmb-have-different-rest-frames-no-observer-try2.lean)

## Result
There is a fixed positive bound δ with the following property. Take any observer, moving at any velocity v relative to us. To first order in v/c, that observer finds a sky direction n and a sky direction m such that

(fractional CMB temperature anisotropy at n) + (velocity-normalised source-count anisotropy at m) ≥ δ.

The counts are normalised by dividing their fractional anisotropy by the Ellis–Baldwin amplification factor 2 + x(1+α).

So there is a minimum amount of anisotropy that cannot be removed by changing frame, and it is the same for every observer. Choosing a frame can make the CMB isotropic, or the matter isotropic, or spread the anisotropy between them. It can never push the combined dipole below δ. The value of δ is ‖vMat − vCMB‖/c.

## How it follows from the hypothesis
1. **Change of frame.** An observer moving at v relative to us adds ⟨v,n⟩/c to both fractional anisotropy maps, to first order. Using the CMB kinematic law, the CMB map for that observer is exactly ⟨vCMB + v, n⟩/c (lemma `cmb_eq`). Using the Ellis–Baldwin law, and dividing out the amplification factor (which is positive because x, α > 0), the counts map is exactly ⟨vMat + v, n⟩/c (lemma `mat_eq`).
2. **Peak of a dipole.** For any vector a there is a unit sky direction n with ⟨a,n⟩ = ‖a‖ (lemma `exists_unit`). If a ≠ 0, take n = a/‖a‖. If a = 0, any direction works.
3. Choose n along vCMB + v and m along vMat + v. The sum of the two anisotropies is then (‖vCMB + v‖ + ‖vMat + v‖)/c.
4. **The difference does not depend on the frame.** (vMat + v) − (vCMB + v) = vMat − vCMB for every v. By the triangle inequality, the sum in step 3 is at least ‖vMat − vCMB‖/c.
5. The hypothesis vMat ≠ vCMB makes this bound strictly positive, so δ = ‖vMat − vCMB‖/c works for every v at once.

## Why the hypothesis is needed
Take a world where the two frames coincide, for example vMat = vCMB = 0 (`needs`). An observer at v = 0 sees both maps vanish everywhere, so no positive δ can work.

The converse also holds (`reverse`). If the frames coincide, the observer moving at −vCMB sees both skies exactly isotropic, which breaks any proposed bound. So within this first-order kinematic model, a frame-independent lower bound on the anisotropy is equivalent to the Secrest–Sarkar frame mismatch. The hypothesis is what supplies the positive, frame-independent value of δ. Without it, a suitable boost removes all the anisotropy.

```lean
/-- Fractional CMB temperature anisotropy in direction `n`, as seen (to first order in v/c)
by an observer moving with velocity `v` relative to us. -/
def cmbAniso (w : World) (v : EuclideanSpace ℝ (Fin 3)) (n : S2) : ℝ :=
  (w.cmbTemp n / w.T0 - 1) + @inner ℝ _ _ v (n : EuclideanSpace ℝ (Fin 3)) / w.c

/-- Fractional source-count anisotropy in direction `n`, divided by the Ellis–Baldwin
amplification `2 + x(1+α)`, as seen by an observer moving with velocity `v` relative to us. -/
def matAniso (w : World) (v : EuclideanSpace ℝ (Fin 3)) (n : S2) : ℝ :=
  (w.counts n / w.nbar - 1) / (2 + w.x * (1 + w.alpha))
    + @inner ℝ _ _ v (n : EuclideanSpace ℝ (Fin 3)) / w.c

/-- There is a positive amount of anisotropy that no change of observer velocity removes:
every observer finds sky directions where the CMB dipole plus the normalised count dipole
is at least `δ`. -/
def Result (w : World) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ v : EuclideanSpace ℝ (Fin 3), ∃ n m : S2,
    δ ≤ cmbAniso w v n + matAniso w v m
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**Match.** The Result says there is one δ > 0 that works for every v. For each v, some pair of directions n, m gives a CMB dipole plus a normalised count dipole of at least δ. The English describes this correctly. The headline "no observer can see an isotropic universe" is looser, but in this model it says the same thing. The sentence "δ = ‖vMat − vCMB‖/c" describes the witness the proof uses. It is not part of the Result, which only asserts that some δ exists. That is a small overstatement, but harmless.

**Not from the wild part.** With the modelling assumptions in place, the observer at v sees a CMB dipole ⟨vCMB+v, n⟩/c and a matter dipole ⟨vMat+v, n⟩/c. The Result then comes down to ‖a+v‖ + ‖b+v‖ ≥ ‖a−b‖ > 0 whenever a ≠ b. That is the triangle inequality. The hypothesis `vMat ≠ vCMB` is only used to make that bound positive. The authors' own `reverse` lemma shows the Result is equivalent to the Hypothesis in this model. So the Result restates "the two frames differ" as "no single boost removes both dipoles", which is what having two different rest frames means. The disputed physics never comes into the proof. The real questions are whether the quasar excess is kinematic, whether it comes from clustering or systematics, and whether the x and α estimates are right. The model actually assumes the count dipole is purely kinematic, which assumes away exactly what the debate is about. No new physical claim is derived.

**Novelty.** The Ellis–Baldwin test is built on this idea: if the matter rest frame and the CMB rest frame disagree, the cosmological principle is violated, because no single frame makes both isotropic. Secrest et al. 2021 and the "Forty years of the Ellis–Baldwin test" review (arXiv:2501.06450) both state it. Neither presents it as a triangle-inequality bound, because it is a direct consequence of the definitions. The data are still disputed: a 2025 reassessment (arXiv:2511.00822) lowers the excess to about 3.6σ. That dispute is irrelevant to this result.

**Verdict:** don't keep it. The Result is a definitional restatement plus a triangle inequality, with no physics content beyond the hypothesis itself.

Searches: "Ellis-Baldwin test quasar dipole CMB dipole different rest frames…"

Sources:
- [A Test of the Cosmological Principle with Quasars (2009.14826)](https://ar5iv.labs.arxiv.org/html/2009.14826)
- [Forty years of the Ellis-Baldwin test (2501.06450)](https://arxiv.org/pdf/2501.06450)
- [The Ellis–Baldwin test (PMC)](https://www.ncbi.nlm.nih.gov/pmc/articles/PMC11821290/)
- [CatWISE2020 Quasar dipole reassessment (2511.00822)](https://arxiv.org/pdf/2511.00822)
- [Testing the cosmological principle with quasars (2606.00551)](https://arxiv.org/pdf/2606.00551)
