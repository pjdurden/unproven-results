# A one percent dark branching forces a real decay channel in which a dark particle lighter than the neutron appears and no visible product carries baryon number

- Hypothesis: #73 Neutrons decay into the dark ([file](../../hypotheses/073-neutrons-decay-into-the-dark.md), [Lean](../../formal/H073.lean))
- Date: 2026-11-29
- Status: REJECTED
- Lean: [073-a-one-percent-dark-branching-forces-a-real-decay-channel-in-try3.lean](073-a-one-percent-dark-branching-forces-a-real-decay-channel-in-try3.lean)

## Result
Take any world allowed by the axioms in which the dark branching fraction rounds to one percent. That world has a final state `s` with a nonzero neutron decay rate that meets both of these conditions:

- `s` contains a dark species whose mass is below the neutron mass of 939.565 MeV.
- No visible (Standard Model) particle in `s` has positive baryon number.

In that channel, no visible product carries the neutron's unit of baryon number. So either baryon number is violated or the dark sector carries it. The upper bound on the dark particle's mass comes from kinematics alone.

## How it follows from the hypothesis
1. `total_pos`: the total rate is at least the beta decay rate, which is positive. So `totalRate > 0`.
2. `dark_pos`: the hypothesis gives `darkRate / totalRate ≥ 1/200`. Multiplying by `totalRate > 0` gives `darkRate > 0`.
3. `exists_dark`: suppose no dark-decay final state had a positive rate. Then every term of the indicator sum would be at most 0, and `tsum_nonpos` would give `darkRate ≤ 0`, which contradicts step 2. So some final state `s` has `DarkDecay s` and `rate s > 0`. That state contains a dark species `i` and no proton.
4. `mem_le_sum`: masses are nonnegative, so the mass of any single member of `s` is at most the total mass of `s`. Energy conservation puts that total below the neutron mass. So `mass i < m_n`.
5. Take any visible `j ∈ s` and suppose it had positive baryon number. Step 4 gives `mass j < m_n`, so the `light_baryon` axiom forces `j = proton`. A dark decay contains no proton, so this is a contradiction. Every visible product therefore has baryon number ≤ 0.

## Why the hypothesis is needed
Take the sample world with dark branching 0. Its only channel with a positive rate is ordinary beta decay `{p, e, ν̄}`. That channel has no dark species, and it contains a proton with baryon number 1, so no final state in this world satisfies Result. The conservation axioms alone never force a dark channel to have a positive rate. Only the nonzero dark rate from the hypothesis does that. Steps 4 and 5 then apply kinematics to that channel.

```lean
/-- Some neutron decay channel with nonzero rate contains a dark particle lighter than
the neutron, while none of its visible products carries positive baryon number. -/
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
- **Match.** The English matches the Lean `Result`: a channel with a positive rate, a dark species lighter than m_n, and no visible product with baryon number > 0. The line "either baryon number is violated or the dark sector carries it" is commentary on the formal statement, not part of it. It doesn't overstate anything.
- **From the wild part.** No. The proof only uses `darkRate > 0`. Any nonzero dark branching fraction gives that, so the 1% figure (the 1/200 to 3/200 window) does no work. Once a dark decay has a positive rate, the rest comes from the definitions and the axioms:
  - "Contains a dark species, no proton" is the definition of `DarkDecay` restated.
  - "Lighter than m_n" comes from the `energy_cons` axiom plus `mass_nonneg`.
  - "No visible baryon" comes from the `light_baryon` axiom, which the model put in by hand, plus the fact that a dark decay has no proton.
  So the result is the statement "a dark channel exists" passed through modelling axioms. The hypothesis does nothing beyond making that channel exist. The `notAlways` example only shows that a dark channel isn't automatic, which is trivially true.
- **Novelty.** It's known, and in a sharper form. Fornal and Grinstein (arXiv:1801.01124) already derive the kinematic window m_p − m_e < m_χ < m_n, with nuclear stability raising the lower bound to about 937.9 MeV. They also discuss that baryon number goes into the dark sector or is violated. The Lean result only gives the weaker bound m_χ < m_n.
- **Search:** "Fornal Grinstein neutron dark decay dark particle mass below neutron mass baryon number carried by dark sector".
- **Verdict:** Not worth keeping. It's trivial, it doesn't depend on the 1% claim, and it's weaker than what the literature already has.
- **Sources:**
  - https://arxiv.org/abs/1801.01124
  - https://ar5iv.arxiv.org/html/1801.01124
  - https://physicsworld.com/a/neutron-anomaly-might-point-to-dark-matter/
  - https://arxiv.org/pdf/1802.08282
