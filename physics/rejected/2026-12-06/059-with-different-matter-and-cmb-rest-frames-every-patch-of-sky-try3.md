# With different matter and CMB rest frames, every patch of sky shows source counts that disagree with the CMB-based prediction

- Hypothesis: #59 The cosmological principle is false ([file](../../hypotheses/059-the-cosmological-principle-is-false.md), [Lean](../../formal/H059.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [059-with-different-matter-and-cmb-rest-frames-every-patch-of-sky-try3.lean](059-with-different-matter-and-cmb-rest-frames-every-patch-of-sky-try3.lean)

## Result
Start from the CMB temperature map. If the CMB dipole is purely kinematic, it predicts the source counts in each direction n:

N_pred(n) = n̄ (1 + (2 + x(1+α)) (T(n)/T0 − 1)).

This is the Ellis–Baldwin count dipole that the CMB-inferred velocity would produce. The Result says the true counts differ from N_pred somewhere inside every nonempty open set of sky directions.

A real survey never covers the whole sky. It masks the Galactic plane, keeps one hemisphere, or covers a small field. Under the hypothesis, any such footprint contains directions where the counts disagree with the CMB-predicted counts, however small or oddly shaped it is. The discrepancy can vanish only on a nowhere-dense set, a single great circle. It never vanishes on an open region.

## How it follows from the hypothesis
1. From `Hypothesis`, the residual velocity u = vMat − vCMB is nonzero.
2. In any direction n, the counts minus the CMB prediction equal n̄ (2 + x(1+α)) ⟨u, n⟩ / c. To show this:
   - Rewrite T(n)/T0 as 1 + ⟨vCMB, n⟩/c using `cmb_kinematic` (`cmb_frac`).
   - Cancel n̄ > 0, and use 2 + x(1+α) > 0 and c > 0.
   
   So the counts match the prediction at n exactly when ⟨u, n⟩ = 0.
3. Key lemma (`exists_inner_ne_on_open`): if u ≠ 0, every nonempty open set U of the sphere contains some n with ⟨u, n⟩ ≠ 0.
   - Pick n0 in U. If ⟨u, n0⟩ ≠ 0, we are done.
   - Otherwise, define the curve γ(t) = (n0 + t u)/‖n0 + t u‖. Its denominator is never zero, because ⟨n0, n0 + t u⟩ = 1. So γ is a continuous map from ℝ into the sphere, with γ(0) = n0.
   - The preimage of U under γ is open and contains 0, so it contains a ball of radius ε around 0, and in particular t = ε/2.
   - At that point ⟨u, γ(t)⟩ = t‖u‖²/‖n0 + t u‖, which is nonzero.
4. Combining steps 2 and 3 gives a direction in U where the counts differ from N_pred.

## Why the hypothesis is needed
In the world with vMat = vCMB = 0 (`needs`), the counts equal the CMB-predicted counts in every direction, so the Result fails even for the full sky. Conversely, `reverse` shows that if vMat = vCMB, the counts match the CMB prediction everywhere. So the Result is equivalent to the hypothesis in this model. The new content is locality: if the frame mismatch is real, no sky mask can hide it.

```lean
/-- Source counts in direction `n` predicted from the CMB temperature map, assuming the
count dipole is the Ellis–Baldwin kinematic dipole of the CMB-inferred velocity. -/
def countsFromCMB (w : World) (n : S2) : ℝ :=
  w.nbar * (1 + (2 + w.x * (1 + w.alpha)) * (w.cmbTemp n / w.T0 - 1))

/-- Every nonempty open patch of sky (any survey footprint) contains a direction where the
observed counts differ from the CMB-predicted counts. -/
def Result (w : World) : Prop :=
  ∀ U : Set S2, IsOpen U → U.Nonempty → ∃ n ∈ U, w.counts n ≠ countsFromCMB w n
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The headline ("every patch of sky shows counts that disagree with the CMB-based prediction") is close to what Result says: every nonempty open set contains at least one direction where the counts differ. But the English adds things Result does not state:
  - It says the discrepancy can vanish only on a single great circle. Result never says where the zeros lie; it only says no open set is free of mismatch.
  - It says the Result is equivalent to the hypothesis. That relies on the separate `needs` and `reverse` theorems, not on Result.
  - "Shows counts that disagree" suggests the whole patch disagrees, when Result guarantees only one point.
  
  Because the English claims more than Result, MATCH fails under the strict "no more" rule.
- **FROM_WILD:** Inside this model, the hypothesis vMat ≠ vCMB is the same thing as saying the residual linear dipole ⟨u, n⟩ is nonzero. Result then follows from basic mathematics: a nonzero linear functional on the sphere vanishes only on a great circle, which is nowhere dense, so it cannot vanish on an open set. The physics (that matter and the CMB have different rest frames) enters only as a nonzero vector u. The model rules out everything that matters in the real debate: clustering dipoles, shot noise, how the mask mixes multipoles, and how x and α vary between sources. Result is a restatement of the hypothesis plus a trivial topological fact, and saying "no mask can hide it" has no practical content when there is no noise. The real problem with partial sky coverage is that the mask mixes the dipole with other multipoles, which a noiseless pointwise statement doesn't touch.
- **NOVELTY:** The amplitude formula (2 + x(1+α))v/c and the comparison of the count dipole with the CMB-predicted dipole are the standard Ellis–Baldwin test. Secrest et al. applied it to CatWISE quasars on about 52.6% of the sky. The fact that a nonzero dipole can't vanish on an open patch is textbook. Nothing new here is worth keeping.
- Search: "Ellis Baldwin test quasar number count dipole CMB kinematic dipole partial sky mask comparison" (standard mode).

Sources:
- [arXiv 2212.07733 ,  Bayesian CatWISE number-count dipole](https://arxiv.org/pdf/2212.07733)
- [arXiv 2511.00822 ,  CatWISE2020 quasar dipole reassessment (mask/mode coupling)](https://arxiv.org/html/2511.00822v1)
- [The Ellis–Baldwin test (PMC review)](https://www.ncbi.nlm.nih.gov/pmc/articles/PMC11821290/)
- [arXiv 2404.07929](https://arxiv.org/pdf/2404.07929v2)
- [arXiv 2212.04925](https://arxiv.org/pdf/2212.04925v1)
- [arXiv 2501.06450](https://arxiv.org/pdf/2501.06450v1)
