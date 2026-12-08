# The count excess over the CMB-kinematic prediction fills exactly one open hemisphere and peaks at its pole

- Hypothesis: #59 The cosmological principle is false ([file](../../hypotheses/059-the-cosmological-principle-is-false.md), [Lean](../../formal/H059.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [059-the-count-excess-over-the-cmb-kinematic-prediction-fills-exa-try2.lean](059-the-count-excess-over-the-cmb-kinematic-prediction-fills-exa-try2.lean)

## Result
`kinPred` is the source-count map an observer would predict from the CMB temperature map alone. It assumes the count dipole is purely kinematic, with the CMB velocity and the Ellis–Baldwin amplitude. `Result` states that there is a single direction e on the sky with two properties:
1. The counts exceed this prediction in exactly the directions n with ⟨e, n⟩ > 0, which is the open hemisphere centred on e. In every other direction they match or fall short of it.
2. The excess (counts minus prediction) is largest at e itself.

So the observed counts minus the CMB-based prediction have a geometric structure: an exact hemispherical split of the sky whose pole is the global maximum of the excess. That pole is a preferred direction. It is fixed by the two maps together and does not depend on n.

## How it follows from the hypothesis
1. (`resid_eq`) The CMB map gives `cmbTemp n / T0 - 1 = ⟨vCMB, n⟩/c`. Put this into `kinPred` and subtract it from the Ellis–Baldwin counts. The residual is exactly `nbar (2 + x(1+α))/c · ⟨vMat − vCMB, n⟩`.
2. The hypothesis says vMat ≠ vCMB, so d = vMat − vCMB is nonzero and has positive norm. Its unit vector e = d/‖d‖ is a point of S².
3. (`key`) Rewrite the residual as C · ⟨e, n⟩ with C = nbar (2 + x(1+α)) ‖d‖ / c. Then C > 0, because nbar, x, α, c > 0 and ‖d‖ > 0. This is the only place the hypothesis is used: without it, C = 0.
4. Since C > 0, the residual is positive exactly when ⟨e, n⟩ > 0. That gives the hemisphere.
5. By Cauchy–Schwarz on the unit sphere, ⟨e, n⟩ ≤ ‖e‖‖n‖ = 1 = ⟨e, e⟩. Multiplying by C ≥ 0 shows the residual at every n is at most the residual at e.

## Why the hypothesis is needed
Take a world where matter and the CMB share a rest frame (vMat = vCMB). By step 1 the residual is then zero everywhere, so no direction has an excess. But any candidate pole e would need an excess at e itself, since ⟨e, e⟩ = 1 > 0. So `Result` fails. `needs` shows this with `mkWorld 0 0`. The same argument proves `reverse`: `Result` implies vMat ≠ vCMB. Within this first-order model, the hemispherical structure is therefore equivalent to the two frames being different.

```lean
/-- Source counts predicted from the CMB temperature map, assuming the count dipole is
purely kinematic with the CMB velocity (Ellis–Baldwin amplitude). -/
def kinPred (w : World) (n : S2) : ℝ :=
  w.nbar * (1 + (2 + w.x * (1 + w.alpha)) * (w.cmbTemp n / w.T0 - 1))

/-- There is a pole `e` such that the counts exceed the CMB-kinematic prediction exactly on the
open hemisphere centred on `e`, and the excess is largest at `e`. -/
def Result (w : World) : Prop :=
  ∃ e : S2, ∀ n : S2,
    (kinPred w n < w.counts n ↔
      0 < @inner ℝ _ _ (e : EuclideanSpace ℝ (Fin 3)) (n : EuclideanSpace ℝ (Fin 3))) ∧
    w.counts n - kinPred w n ≤ w.counts e - kinPred w e
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** Most of the English matches `Result`, but it says more than `Result` does in two places. "Fills exactly one open hemisphere" and "a single direction e" claim the pole is unique. `Result` only says some pole e exists. It does not say that pole is unique. Uniqueness happens to be true when C > 0, but it is not what `Result` states. Also, "the excess is largest at e" fits the non-strict ≤, but "peaks at its pole" is easily read as a strict, unique maximum, and `Result` does not give that. Since I am unsure, the rule says NO.
- **FROM_WILD.** The result does use the hypothesis, but trivially. Both maps are defined as linear dipoles in the World structure. So by plain algebra the residual is C⟨vMat − vCMB, n⟩, a linear function on S². Any nonzero linear function on S² is positive on an open hemisphere and largest at its pole (Cauchy–Schwarz). Writing "vMat ≠ vCMB" as "the residual has a nonzero dipole" restates the hypothesis inside the model. The proof's own `reverse` theorem shows `Result` ⇔ `Hypothesis`. None of the physics content of the cosmological-principle question is involved. That content would be whether the excess is kinematic or intrinsic, and whether the effect is real or a systematic. Here it is all fixed by the modelling assumptions. In short, the result is the hypothesis restated.
- **NOVELTY.** This is the standard Ellis–Baldwin (1984) test. Predict the count dipole [2 + x(1+α)]β from the CMB velocity and look at the leftover dipole. Secrest et al. 2021 report exactly such an excess: about 4.9σ, aligned about 27° from the CMB dipole. A 2025 reassessment puts it at about 3.4–3.6σ. That the leftover is a dipole with a hemispherical sign pattern follows immediately from the first-order model.
- **Verdict:** not worth keeping. It is a tautological rewording of the hypothesis under a linear dipole model, with no new physical content.
- Sources: [Secrest et al., arXiv:2009.14826](https://ar5iv.arxiv.org/html/2009.14826); [CatWISE2020 dipole reassessment, arXiv:2511.00822](https://arxiv.org/html/2511.00822v1); [On the kinematic cosmic dipole tension, arXiv:2111.03616](https://arxiv.org/pdf/2111.03616); [Quaia Bayesian dipole, arXiv:2311.14938](https://arxiv.org/pdf/2311.14938); [CERN slides, "The Dipole Problem in Cosmology"](https://indico.cern.ch/event/1303342/contributions/5481813/attachments/2712558/4710500/The%20Dipole%20Problem%20in%20Cosmology.pdf)
