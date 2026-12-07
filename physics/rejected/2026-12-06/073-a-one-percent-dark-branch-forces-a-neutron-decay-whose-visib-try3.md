# A one percent dark branch forces a neutron decay whose visible products carry no baryon number

- Hypothesis: #73 Neutrons decay into the dark ([file](../../hypotheses/073-neutrons-decay-into-the-dark.md), [Lean](../../formal/H073.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [073-a-one-percent-dark-branch-forces-a-neutron-decay-whose-visib-try3.lean](073-a-one-percent-dark-branch-forces-a-neutron-decay-whose-visib-try3.lean)

## Result
In any World where about one percent of neutron decays are dark, there is a decay channel with nonzero rate that has two properties:
1. It contains a dark particle lighter than the neutron (939.565 MeV).
2. None of its visible products carries positive baryon number.

So in that channel, the neutron's baryon number leaves the visible world. Either some dark particle lighter than the neutron carries it, or the decay breaks baryon number. Ordinary beta decay always leaves baryon number 1 in the visible sector, which is why no world without dark decays has such a channel.

## How it follows from the hypothesis
1. The Hypothesis gives `darkBranching ≥ 1/200`. That rules out `darkRate = 0`, because then the branching would be 0 (`darkRate_ne`).
2. If no channel with positive rate were a dark decay, every term in the sum defining `darkRate` would be zero. Each rate is either positive or zero, and the indicator removes the rest. The sum would then be 0, which contradicts step 1. So some channel `s` has positive rate, contains a dark particle and contains no proton (`exists_dark_channel`).
3. Energy conservation says the masses in `s` add up to less than the neutron mass. All masses are nonnegative, so each product of `s` on its own is lighter than the neutron (`mem_mass_lt`). In particular the dark particle found in step 2 is lighter than the neutron.
4. Suppose a visible product of `s` had positive baryon number. By step 3 it is lighter than the neutron, so `light_baryon` says it is the proton. But `s` contains no proton. So every visible product has baryon number at most 0.

## Why the hypothesis is needed
In `sample 0` (the standard-physics world with no dark branch), the only channel with positive rate is ordinary beta decay `p e ν̄`. It has no dark product at all, so `Result` fails there (`needs`). Without a nonzero dark branching, the model's conservation rules allow only decays that keep the neutron's baryon number among visible particles.

```lean
/-- Some neutron decay channel with nonzero rate contains a dark particle lighter than
the neutron, and none of its visible products carries positive baryon number. -/
def Result (w : World) : Prop :=
  ∃ s : Multiset (Fin w.n), 0 < w.rate s ∧
    (∃ i ∈ s, w.dark i ∧ w.mass i < neutronMass) ∧
    ∀ j ∈ s, ¬ w.dark j → w.baryon j ≤ 0
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The two numbered properties say what `Result` says. The final state has positive rate, it contains a dark particle lighter than 939.565 MeV, and every visible product has baryon number ≤ 0. Two small problems, not enough to fail the match:
  - The title says "carry no baryon number". `Result` allows negative values, so "no positive baryon number" is the accurate wording.
  - The sentence "either a dark particle carries it, or the decay breaks baryon number" is commentary, not part of `Result`.
- **From the wild part.** The proof uses only one fact from the hypothesis: `darkRate ≠ 0`. The one-percent window does no work. Any dark branching above zero gives the same result. Everything else follows from definitions and modelling assumptions:
  - `DarkDecay` is defined as "some product is dark and the proton is not emitted". So "a dark particle is in the channel and the proton is not" is just that definition unpacked.
  - "The dark particle is lighter than the neutron" comes from the `energy_cons` and `mass_nonneg` axioms.
  - "No visible product has positive baryon number" comes from the `light_baryon` axiom (the proton is the only visible baryon lighter than the neutron), together with no proton being emitted. That axiom was built into the model.
  
  So the result restates "a dark decay channel exists" in terms of the model's axioms. The physical content is not derived. Nothing in the Lean model makes the dark particle carry baryon number, since `baryon_cons` exempts final states with any dark particle in them.
- **Novelty.** The point that a neutron decaying into a dark particle must hand baryon number to the dark sector is the premise of Fornal and Grinstein's 2018 paper. In that model the dark fermion χ has baryon number 1. The literature also gives a much sharper mass bound than "lighter than the neutron": about 937.9–938.8 MeV, set by the stability of ⁹Be and other nuclei. The Lean result is a weaker form of known statements. Searched: "Fornal Grinstein neutron dark decay dark particle carries baryon number mass range".
- **Verdict.** Not worth keeping. It is almost a tautology, the "1%" claim plays no real role, and the physics is already known in a stronger form.

Sources:
- [Fornal & Grinstein, arXiv:1801.01124](https://arxiv.org/pdf/1801.01124.pdf)
- [OSTI: Dark Matter Interpretation of the Neutron Decay Anomaly](https://www.osti.gov/pages/biblio/1436537-dark-matter-interpretation-neutron-decay-anomaly)
- [Testing dark decays of baryons in neutron stars, arXiv:1802.08282](https://arxiv.org/pdf/1802.08282)
- [Consequences of neutron decay inside neutron stars, arXiv:2203.02758](https://arxiv.org/pdf/2203.02758)
- [Cornell dark neutron slides](https://conferences-dev.lbl.gov/event/137/contributions/458/attachments/370/1836/21-0-Cornell_Dark_Neutron.pdf)
- [ar5iv 1810.00862](https://ar5iv.labs.arxiv.org/html/1810.00862)
