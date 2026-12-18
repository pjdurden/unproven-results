# Everpresent Λ can overshoot the matter density by any factor up to √V/10, in both signs

- Hypothesis: #60 The cosmological constant fluctuates ([file](../../hypotheses/060-the-cosmological-constant-fluctuates.md), [Lean](../../formal/H060.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [060-everpresent-can-overshoot-the-matter-density-by-any-factor-u-try2.lean](060-everpresent-can-overshoot-the-matter-density-by-any-factor-u-try2.lean)

## Result

Take any epoch k and any factor M ≥ 0 with 100 M² < V_k, where V_k is the 4-volume of the causal past in Planck units. Then two events each have positive probability:

- the dark energy is above M times the matter density: ρΛ_k > M ρM_k;
- the dark energy is below minus M times the matter density: ρΛ_k < −M ρM_k.

Today √V is about 10^120. So the hypothesis says dark energy could, with nonzero probability, be up to about 10^119 times the ambient density, in either sign.

The surprising part is that this works in both directions. A rescaled Poisson count is bounded on one side: the count N can never go below 0, so one sign of ρΛ can never be larger than |α|. The "comparable to ambient density" clause sets the coupling at |α| ≥ √V ρM / 10. That lifts this bounded side above every M ρM with M < √V/10. Without that clause, the bounded side can sit below the matter density for every history.

## How it follows from the hypothesis

1. From clause (2), ρM_k²/100 ≤ α²/V_k. So ρM_k² V_k ≤ 100 α².
2. Combine this with 100 M² < V_k. This gives (M ρM_k)² < α², so M ρM_k < |α|.
3. Fix a count n. By clause (1), almost surely on histories with N_k = n, the dark energy equals α (n − V_k)/V_k.
4. Fix the shell counts up to epoch k: all shells are 0 except shell k, which holds n. The `law` field gives this cylinder probability ∏ poisL(dV_i, s_i). Every shell volume dV_i is positive because V is positive and increasing, so the probability is positive. On this cylinder N_k = n, so any event that holds almost surely when N_k = n has positive probability.
5. Bounded side: take n = 0 (empty causal past). Then ρΛ_k = −α. By step 2 this is above M ρM_k if α < 0, and below −M ρM_k if α > 0.
6. Unbounded side: choose a natural number n > V_k + M ρM_k V_k/|α|. Then |α|(n − V_k)/V_k > M ρM_k, which gives the opposite sign.
7. Steps 5 and 6 together cover both events, for either sign of α. This needs α ≠ 0.

## Why the hypothesis is needed

Take the world W0. Its kinematics and Poisson sprinkling are the same as in the satisfying world, but its dark energy is identically 0. At k = 0 and M = 0, the event {0 < ρΛ_0} is empty, so its probability is 0 and Result fails. The argument also relies on clause (2) itself. With a small coupling |α| < M ρM_k, the void-side value −α never gets past M ρM_k, and one of the two events has probability 0.

```lean
open MeasureTheory

/-- At every epoch, for every factor `M ≥ 0` with `100 M² < V`, the dark energy exceeds
`M` times the ambient density with positive probability, and falls below `-M` times it
with positive probability. -/
def Result (w : World) : Prop :=
  ∀ (k : ℕ) (M : ℝ), 0 ≤ M → 100 * M ^ 2 < w.V k →
    0 < w.P {ω | M * w.rhoM k < w.rhoL k ω} ∧
    0 < w.P {ω | w.rhoL k ω < -(M * w.rhoM k)}
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English describes Result accurately. For every epoch k and every M ≥ 0 with 100M² < V_k, both events {ρΛ > MρM} and {ρΛ < −MρM} have positive probability. "Today √V ≈ 10^120" is outside illustration, not part of Result. It is still labelled as an outside number, so it is not an overclaim.
- **FROM_WILD.** Result rests on two things, and neither is the wild physics:
  - (a) A Poisson count has full support on ℕ. It is unbounded above, and N = 0 has positive mass. Any nonzero rescaling α(N−V)/V therefore crosses any finite threshold above, with positive probability.
  - (b) Clause (2) is used only as an inequality, |α| ≥ √V·ρM/10, to put the "empty causal past" value −α above MρM.

  The derivation is elementary support-of-a-distribution reasoning plus one line of algebra. Clause (3), the sign changes, is never used.
- **Positive probability is not a physical claim.** The bounded-side event needs N_k = 0, an empty causal past. Its probability is e^{−V} ≈ e^{−10^240}. The unbounded-side events are 10^119-sigma tails. "Positive probability" says nothing about how dark energy behaves observationally or typically. The "surprise" that both signs work is simply that the void value happens to equal −α, which clause (2) makes large.
- **It is an artifact of the formalisation.** Result follows from writing ρΛ as an exact linear function of a raw Poisson count, not from Sorkin's mechanism. Any α·(Poisson − mean)/mean has this property. The headline "overshoot by up to 10^119" just restates that |α|/ρM can reach about √V/10, which is clause (2) rewritten.
- **Literature.** The literature already discusses unbounded Poisson fluctuations, Λ fluctuations of either sign, and that Λ ~ V^{-1/2} tracks the ambient density. Ahmed et al. note that half the fluctuations are negative and propose positive-semidefinite variants. Zuntz and the "Strong constraint" paper treat large-fluctuation histories as the model's known problem. I found no paper stating this exact "positive probability for every M < √V/10" form. That form is trivial and has no physical content, so it adds nothing new.
- **Verdict:** not worth keeping.

Sources:
- [Ahmed, Dodelson, Greene, Sorkin, astro-ph/0209274](https://arxiv.org/abs/astro-ph/0209274)
- [A Strong Constraint on Ever-Present Lambda, gr-qc/0612128](https://arxiv.org/pdf/gr-qc/0612128)
- [Everpresent Lambda II: Structural Stability, arXiv:1210.2589](https://arxiv.org/pdf/1210.2589)
- [arXiv:1703.06265](https://ar5iv.arxiv.org/html/1703.06265)
- [The CMB in a Causal Set Universe, arXiv:0711.2904](https://arxiv.org/pdf/0711.2904)
- [The causal set approach to quantum gravity, arXiv:1903.11544](https://arxiv.org/pdf/1903.11544)
