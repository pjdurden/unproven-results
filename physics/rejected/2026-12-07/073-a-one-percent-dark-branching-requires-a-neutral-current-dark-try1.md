# A one percent dark branching requires a neutral-current dark channel with a sub-neutron dark state and no visible baryon

- Hypothesis: #73 Neutrons decay into the dark ([file](../../hypotheses/073-neutrons-decay-into-the-dark.md), [Lean](../../formal/H073.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [073-a-one-percent-dark-branching-requires-a-neutral-current-dark-try1.lean](073-a-one-percent-dark-branching-requires-a-neutral-current-dark-try1.lean)

## Result
In every world where about one percent of neutron decays are dark, there is a final state `s` with these properties:
- the neutron really decays into `s` (its rate is positive);
- `s` contains no proton;
- `s` contains a dark species lighter than the neutron (below 939.565 MeV);
- every visible product in `s` has baryon number at most zero.

So in this channel the visible sector loses the neutron's baryon number. A dark state must carry it away while staying below the neutron mass. Fornal and Grinstein's dark-decay picture depends on this mass window. Here the window follows from the conservation laws in `World`.

## How it follows from the hypothesis
1. The hypothesis gives `darkBranching ≥ 1/200`. Suppose every dark-decay final state had zero rate. Then every term of the indicator sum would be zero, so `darkRate = 0` and `darkBranching = 0/totalRate = 0`. That is a contradiction. So some final state `s` is a dark decay (it has a dark species and no proton) with `0 < rate s` (`exists_dark_channel`).
2. By energy conservation, the masses in `s` add up to less than the neutron mass. All masses are nonnegative, so each single product of `s` is lighter than the neutron (`mem_mass_lt`). In particular, the dark product found in step 1 is lighter than the neutron.
3. Suppose a visible product `j` of `s` had positive baryon number. By step 2 it is lighter than the neutron, so `light_baryon` forces `j = proton`. Then the proton would be in `s`, which contradicts the dark-decay condition. So every visible product has baryon number at most zero.

## Why the hypothesis is needed
Take the sample world with zero dark branching. Its only decay channel with positive rate is ordinary beta decay `p e ν̄`. That channel contains a proton, so no final state satisfies the Result (`needs`). The Result holds only because the hypothesis forces a dark channel to be open.

```lean
/-- A dark channel that actually occurs, emits no proton, contains a dark species lighter
than the neutron, and has no visible product carrying positive baryon number. -/
def Result (w : World) : Prop :=
  ∃ s : Multiset (Fin w.n), 0 < w.rate s ∧ w.proton ∉ s ∧
    (∃ i ∈ s, w.dark i ∧ w.mass i < neutronMass) ∧
    ∀ j ∈ s, ¬ w.dark j → w.baryon j ≤ 0
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The bulleted English statement matches `Result`, but the surrounding text claims more than `Result` says:
  - **"Neutral-current dark channel" in the headline.** `Result` does not mention currents. Charge conservation only gives a total charge of zero, which ordinary beta decay also has.
  - **"A dark state must carry [the baryon number] away".** `baryon_cons` only applies to final states that are entirely visible, so nothing gives dark species any baryon number. `Result` only says that visible products have baryon number ≤ 0.
  - **"No visible baryon" in the headline.** `Result` allows visible antibaryons (negative baryon number). It is a weaker statement.
- **FROM_WILD.** The hypothesis is used only to show `darkRate > 0`. Any nonzero dark branching would work equally well, so "about one percent" (1/200 to 3/200) does no work. Once a channel is open, the other conclusions come from the modelling assumptions written into `World`:
  - "Lighter than the neutron" comes from `energy_cons` plus `mass_nonneg`.
  - "No proton" is part of how `DarkDecay` is defined.
  - "Visible baryon number ≤ 0" is `light_baryon` applied to the definition.

  So `Result` is just the unpacked statement "some dark channel has nonzero rate" plus energy conservation. It is not a consequence of the wild claim. The "Why the hypothesis is needed" example only shows that a channel has to be open, not that the 1% matters.
- **NOVELTY.** Fornal and Grinstein's paper already states the kinematic condition m_p − m_e < M_f < m_n for the dark final state. It also requires the dark particle to carry baryon number. Later work narrows the window to about 937.9–938.7 MeV, using the stability of nuclei such as ⁹Be. The `Result` here is a weaker version of that known mass window: it gives only the upper bound and has no lower bound.
- **Verdict:** not worth keeping. The physics is trivial, the use of the hypothesis is decorative, the English overclaims, and the content is already known.
- **Search run:** one query, "Fornal Grinstein neutron dark decay dark particle mass window … baryon number".
- **Sources:**
  - [arXiv 1801.01124 (Fornal and Grinstein 2018)](https://arxiv.org/pdf/1801.01124v2)
  - [OSTI: Dark Matter Interpretation of the Neutron Decay Anomaly](https://www.osti.gov/pages/biblio/1436537-dark-matter-interpretation-neutron-decay-anomaly)
  - [arXiv 2306.07509](https://arxiv.org/pdf/2306.07509)
  - [Cornell Dark Neutron slides](https://conferences-dev.lbl.gov/event/137/contributions/458/attachments/370/1836/21-0-Cornell_Dark_Neutron.pdf)
  - [arXiv 1802.08282](https://arxiv.org/pdf/1802.08282)
  - [Fornal BLV2020 slides](https://indico.fnal.gov/event/44269/contributions/190577/attachments/130908/159882/B_Fornal_BLV2020.pdf)
