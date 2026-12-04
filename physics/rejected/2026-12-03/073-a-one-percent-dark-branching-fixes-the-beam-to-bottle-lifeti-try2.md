# A one-percent dark branching fixes the beam-to-bottle lifetime ratio between 200/199 and 200/197

- Hypothesis: #73 Neutrons decay into the dark ([file](../../hypotheses/073-neutrons-decay-into-the-dark.md), [Lean](../../formal/H073.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [073-a-one-percent-dark-branching-fixes-the-beam-to-bottle-lifeti-try2.lean](073-a-one-percent-dark-branching-fixes-the-beam-to-bottle-lifeti-try2.lean)

## Result
In every World where the free neutron decays, the following holds. If the dark branching fraction is within the hypothesis window, then the beam lifetime (which counts emitted protons) is longer than the bottle lifetime (which counts surviving neutrons), with

200/199 · τ_bottle ≤ τ_beam < 200/197 · τ_bottle.

The converse also holds: this lifetime window implies the hypothesis.

So the gap τ_beam − τ_bottle is at least τ_bottle/199 and less than 3τ_bottle/197. For τ_bottle ≈ 878 s that is between about 4.4 s and 13.4 s.

The literature result is only a lower bound on τ_beam. Exotic decays that are neither dark nor emit a proton could, in principle, widen the gap without limit. The surprising part here is the upper bound. The axioms of the World structure rule out every invisible channel except the dark ones, so the gap is fixed from both sides by the 1/200 to 3/200 window.

## How it follows from the hypothesis
1. **A positive baryon in a sum.** If a sum of integer baryon numbers over a multiset is positive, some member has positive baryon number. This is `exists_pos_of_sum_pos`.
2. **One product cannot outweigh the final state.** Masses are nonnegative, so no single product is heavier than the whole final state. This is `le_sum_map`.
3. **Every all-visible decay emits a proton.** Baryon conservation makes the visible final state's baryon number equal to 1. By step 1, some visible product has positive baryon number. By step 2 and energy conservation, that product is lighter than the neutron, so `light_baryon` makes it the proton. This is `visible_has_proton`.
4. **Each channel's rate splits exactly.** Every channel's rate equals its proton-emitting part plus its dark part. A channel with a proton is not a dark decay. A positive-rate channel without a proton must, by step 3, contain a dark particle, so it is a dark decay. This is `rate_split`.
5. **The total rate splits the same way.** Both parts are summable, bounded between 0 and `rate`. Adding the two sums gives totalRate = protonRate + darkRate. This is `total_split`.
6. **The branching window bounds the proton rate.** The hypothesis forces totalRate > 0 and puts darkRate between T/200 and 3T/200, where T is the total rate. Step 5 then puts protonRate between 197T/200 and 199T/200. Taking reciprocals gives the lifetime window. This is `main`.
7. **The converse.** The lifetime window forces T > 0 and protonRate > 0. Reversing the reciprocal bounds and applying step 5 recovers the branching window. This is `reverse`.

## Why the hypothesis is needed
A single nonzero dark rate is not enough: the window uses both the 1/200 and the 3/200 endpoints. Since Result implies Hypothesis, any world outside the window breaks Result. For example, the sample world with zero dark branching has τ_beam = τ_bottle, which violates the lower bound. This is `needs`.

```lean
/-- The beam lifetime exceeds the bottle lifetime by a factor in [200/199, 200/197). -/
def Result (w : World) : Prop :=
  200 / 199 * w.bottleLifetime ≤ w.beamLifetime ∧
    w.beamLifetime < 200 / 197 * w.bottleLifetime
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The algebra of the main claim is right. If protonRate = T(1−B), then τ_beam/τ_bottle = 1/(1−B), and B in [1/200, 3/200) gives exactly [200/199, 200/197). But the English claims more than Result says. It also asserts the converse (that the window implies Hypothesis), which is a separate theorem (`reverse`) and not part of `Result`. It adds numbers in seconds for τ_bottle ≈ 878 s. And it says the upper bound is "surprising" and beyond the literature. That upper bound comes only from the World axioms: every decay either emits a proton or is dark. No other invisible channel is allowed, and the proton is the only visible baryon lighter than the neutron. So it is an artifact of the model, not a physics result. Since the claim says more than Result, the answer is NO.
- **FROM_WILD:** Result is the hypothesis restated through one reciprocal, and the claim itself proves the two are equivalent. The only work is bookkeeping. `total_split` (total = proton + dark) follows from the modelling axioms: baryon conservation, `light_baryon`, energy conservation, and the definition of DarkDecay, which requires no proton. After that it is 1/(1−B) arithmetic. Nothing depends on the physics of neutron dark decay. Any world that loses 1% of decays to some protonless channel gives the same ratio. The hypothesis is used as a restatement, so the answer is NO.
- **NOVELTY:** This is equation 5 of Fornal–Grinstein, τ_beam = τ_n / Br(n→p+anything), with Br ≈ 99% picked to explain the measured gap of 888.0 s (beam) against about 878.4 s (bottle). The 2023 review gives the same relation as τ_bottle = τ_beam·Br(n→p+anything). The formalization adds an upper bound, but that bound comes from the window and the closed-world axioms, not from new physics. One further point: the review notes that experimental searches have already ruled out the simplest 1% channels (such as n→χγ).
- Searches: "Fornal Grinstein neutron dark decay beam lifetime bottle lifetime branching fraction".
- Sources: [arXiv:1801.01124](https://arxiv.org/pdf/1801.01124v2), [arXiv:2306.11349](https://web3.arxiv.org/pdf/2306.11349), [arXiv:1811.03086](https://arxiv.org/pdf/1811.03086)
