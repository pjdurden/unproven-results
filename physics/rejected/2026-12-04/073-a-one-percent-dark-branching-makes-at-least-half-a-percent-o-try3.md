# A one percent dark branching makes at least half a percent of neutron decays lose baryon number from the visible sector

- Hypothesis: #73 Neutrons decay into the dark ([file](../../hypotheses/073-neutrons-decay-into-the-dark.md), [Lean](../../formal/H073.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [073-a-one-percent-dark-branching-makes-at-least-half-a-percent-o-try3.lean](073-a-one-percent-dark-branching-makes-at-least-half-a-percent-o-try3.lean)

## Result
Call a final state *visibly baryon-free* if none of its visible (Standard Model) products has positive baryon number. If about one percent of neutron decays are dark, then visibly baryon-free final states make up at least 1/200 of the total neutron decay rate:

  Γ(n → final states with no visible baryon) ≥ Γ_total / 200.

A detector that sees only Standard Model particles would therefore record baryon number vanishing in at least 0.5% of free neutron decays. No visible final state can produce this, because every purely visible decay conserves baryon number.

## How it follows from the hypothesis
1. **Total rate is positive.** Every rate is nonnegative, so Γ_total ≥ 0. If Γ_total were 0, the dark branching ratio would be 0, which contradicts the lower bound 1/200 in the hypothesis. So Γ_total > 0.
2. **Dark rate is large.** From darkRate / Γ_total ≥ 1/200 with Γ_total > 0, we get darkRate ≥ Γ_total / 200.
3. **Each product of a decay is lighter than the neutron.** Masses are nonnegative, so a single product's mass is at most the sum of the final-state masses. By energy conservation, that sum is below the neutron mass for any channel with positive rate.
4. **The only visible baryon allowed is the proton, and dark decays exclude it.** Take a dark decay with positive rate and a visible product i with baryon number > 0. Step 3 says i is lighter than the neutron, so `light_baryon` makes i the proton. A dark decay contains no proton, so this is a contradiction. Every positive-rate dark channel is therefore visibly baryon-free.
5. **Compare the sums.** Step 4 gives, channel by channel, (dark-decay indicator) × rate ≤ (visibly-baryon-free indicator) × rate. Channels with zero rate contribute 0 to both sides. Both indicator sums are summable, and `hasSum_le` gives darkRate ≤ baryonLossRate.
6. Steps 2 and 5 together give Γ_total / 200 ≤ baryonLossRate.

## Why the hypothesis is needed
Take the sample world with no dark rate. Its only open channel is p e⁻ ν̄, and that contains a visible proton with baryon number 1, so the visibly baryon-free rate is exactly 0. The total rate is 1, so the Result would need 1/200 ≤ 0, which is false. Without the dark sector, energy conservation, the rule that the proton is the only light visible baryon, and visible baryon conservation together force every decay to keep its baryon visible.

```lean
/-- Final states in which no visible product carries positive baryon number. -/
def baryonLost (w : World) : Set (Multiset (Fin w.n)) :=
  {s | ∀ i ∈ s, ¬ w.dark i → w.baryon i ≤ 0}

/-- Total rate of neutron decays whose baryon number disappears from the visible sector. -/
def baryonLossRate (w : World) : ℝ :=
  ∑' s, Set.indicator (baryonLost w) w.rate s

/-- At least half a percent of all neutron decays lose baryon number from the visible sector. -/
def Result (w : World) : Prop :=
  w.totalRate / 200 ≤ baryonLossRate w
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**1. MATCH. Yes, with small caveats.** The core English statement matches `Result`: totalRate/200 ≤ baryonLossRate, where baryonLost means no visible product has positive baryon number. The extra sentence about "a detector … would record baryon number vanishing" is interpretation, not part of the Lean statement. The other extra sentence, "no visible final state can produce this", is true in the model: a purely visible decay with positive rate has baryon sum 1, so it needs a positive-baryon visible product. Neither sentence claims more than `Result` supports. The headline says "one percent dark branching", but only the lower bound of 1/200 is used, so the claim is a little weaker than its framing. That is harmless.

**2. FROM_WILD. No.** The proof is mostly bookkeeping built into the definitions:
- `DarkDecay` is defined to exclude the proton by hand.
- `energy_cons` together with `mass_nonneg` and `light_baryon` says the only visible light baryon is the proton.
- Together these make every positive-rate dark channel visibly baryon-free just from the modelling axioms. That gives darkRate ≤ baryonLossRate in every World, whatever the hypothesis says.

The hypothesis is used only to supply darkRate ≥ totalRate/200, so the 1/200 in the Result is the hypothesis's own lower bound passed through unchanged. The Result is a weakened restatement of the hypothesis through a definitional inclusion. The "why the hypothesis is needed" sample only shows that some dark rate is needed. It does not show that the wild part does any real work.

**3. NOVELTY. Known.** The physical content is that dark neutron decays remove baryon number from the visible sector, carried off by χ. That is the starting point of the Fornal–Grinstein proposal. Their χ carries baryon number, or else the model uses an explicit baryon-number-violating χn mixing. The neutron-star follow-ups are built on baryon number being converted into the dark sector. A 0.5% "visible baryon loss" fraction is just the dark branching ratio under another name.

Searches: "Fornal Grinstein neutron dark decay dark particle baryon number conservation n → χ γ".

Verdict: not worth keeping. It is a tautological consequence of the definitions with the hypothesis's own number passed through, and its physical content is the premise of the source paper.

Sources:
- [Fornal & Grinstein, arXiv:1801.01124](https://arxiv.org/pdf/1801.01124v2)
- [OSTI record, "Dark Matter Interpretation of the Neutron Decay Anomaly"](https://www.osti.gov/pages/biblio/1436537-dark-matter-interpretation-neutron-decay-anomaly)
- [Testing dark decays of baryons in neutron stars, arXiv:1802.08282](https://arxiv.org/pdf/1802.08282)
- [Consequences of neutron decay inside neutron stars, arXiv:2203.02758](https://arxiv.org/pdf/2203.02758)
- [Fornal, BLV2020 talk](https://indico.fnal.gov/event/44269/contributions/190577/attachments/130908/159882/B_Fornal_BLV2020.pdf)
