# Without a shared rest frame, the Ellis–Baldwin prediction from the CMB fails in some direction

- Hypothesis: #59 The cosmological principle is false ([file](../../hypotheses/059-the-cosmological-principle-is-false.md), [Lean](../../formal/H059.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [059-without-a-shared-rest-frame-the-ellis-baldwin-prediction-fro-try1.lean](059-without-a-shared-rest-frame-the-ellis-baldwin-prediction-fro-try1.lean)

## Result
Suppose we know the CMB temperature map T(n) and the source-count parameters nbar, x and α. The standard test of the cosmological principle then predicts the number counts in every direction n:

N_pred(n) = nbar · [1 + (2 + x(1+α)) · (T(n)/T0 − 1)].

The Result says this prediction fails somewhere on the sky: there is a direction n where the observed counts N(n) differ from N_pred(n). So the counts cannot be fully predicted from the CMB map. The converse also holds (`reverse`): if such a direction exists, the two rest frames differ.

## How it follows from the hypothesis
1. **Turning the temperature map into a velocity term.** By the kinematic CMB model, T(n)/T0 − 1 equals ⟨v_CMB, n⟩/c (`hT`, inside `key`).
2. **Matching counts in one direction.** Put this and the Ellis–Baldwin count law into N(n) = N_pred(n). The equation becomes (nbar·K/c)·(⟨v_Mat,n⟩ − ⟨v_CMB,n⟩) = 0, where K = 2 + x(1+α). Since x > 0 and α > 0, K is positive, so the prefactor nbar·K/c is not zero. The counts therefore match the prediction at n exactly when ⟨v_Mat,n⟩ = ⟨v_CMB,n⟩ (`key`).
3. **Assume, for contradiction, that the prediction holds everywhere** (`hall`). Let d = v_Mat − v_CMB. The hypothesis says d ≠ 0, so ‖d‖ ≠ 0. Then d/‖d‖ has length 1, so it is a valid observation direction.
4. **Testing that one direction.** By step 2, ⟨d, d/‖d‖⟩ = 0. But the left side equals ‖d‖⁻¹‖d‖² = ‖d‖, which is not zero. This contradiction shows that some direction breaks the prediction (`main`).
5. **The converse.** If v_Mat = v_CMB, step 2 gives agreement in every direction. So a direction where the prediction fails forces the two frames to differ (`reverse`).

## Why the hypothesis is needed
Take a world where both velocities are zero. There the counts match the CMB-based prediction in every direction, so the Result is false (`needs`). The proof uses the frame mismatch once, to build the direction d/‖d‖ where the prediction breaks. Because of `reverse`, the Result is exactly as strong as the hypothesis, stated as something you can observe on the sky.

```lean
/-- The number counts predicted from the CMB map by the Ellis–Baldwin relation,
assuming matter shares the CMB rest frame. -/
def ebPrediction (w : World) (n : S2) : ℝ :=
  w.nbar * (1 + (2 + w.x * (1 + w.alpha)) * (w.cmbTemp n / w.T0 - 1))

/-- Somewhere on the sky the observed source counts differ from the CMB-based prediction. -/
def Result (w : World) : Prop := ∃ n : S2, w.counts n ≠ ebPrediction w n
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: Not worth keeping. The result is the hypothesis said again in sky-observable terms.

**MATCH.** The English claim is the same as `Result`: some direction n has N(n) ≠ N_pred(n). The talk of the converse (`reverse`) and of this being "the standard test" is extra commentary, but it doesn't change what `Result` says.

**FROM_WILD.** The proof uses no physics beyond the two linear modelling assumptions in `World`.
- Under those assumptions, both the counts and the CMB-based prediction are the function nbar·(1 + K⟨v,n⟩/c) on the unit sphere. The counts use v_Mat and the prediction uses v_CMB. K > 0 because x and α are positive.
- So `Result` comes down to one fact: two different vectors give different inner products along some unit direction, namely d/‖d‖. That is basic linear algebra.
- The file proves `reverse` itself, so `Result` is equivalent to `Hypothesis` given the model. It restates the hypothesis rather than deriving anything new from it.
- The hard physics, such as whether quasar counts really trace the matter rest frame or are skewed by clustering and survey systematics, is assumed in the model, not derived.
- Nothing here says anything about whether the cosmological principle is actually true.

**NOVELTY.** This is the Ellis–Baldwin test (Ellis & Baldwin 1984). The idea that counts disagreeing with the CMB-predicted dipole means the two rest frames differ is exactly how Secrest et al. and later papers interpret their results. Searches found the standard dipole amplitude 𝒟 = [2 + x(1+α)]v/c and the following results:
- CatWISE2020 quasars: the amplitude is about twice the expected value, rejecting the purely kinematic explanation at 4.9σ.
- A reassessment that includes clustering and survey geometry lowers this to about 3.4–3.6σ.
- DESI DR1 quasars are consistent with the purely kinematic CMB dipole.

The Lean statement adds nothing to this known framework.

Search: "Ellis Baldwin test quasar dipole CMB kinematic prediction mismatch rest frame"

Sources:
- [The Ellis–Baldwin test (PMC review)](https://www.ncbi.nlm.nih.gov/pmc/articles/PMC11821290/)
- [The CatWISE2020 Quasar dipole: A Reassessment of the Cosmic Dipole Anomaly](https://arxiv.org/pdf/2511.00822)
- [A&A 2026, DESI quasar dipole](https://www.aanda.org/10.1051/0004-6361/202556955)
- [arXiv 2501.06450](https://arxiv.org/pdf/2501.06450v1)
- [Testing the cosmological principle with quasars](https://arxiv.org/pdf/2606.00551)
- [arXiv 2212.04925](https://arxiv.org/pdf/2212.04925v1)
- [arXiv 2602.05700](https://arxiv.org/html/2602.05700v2)
