# A percent-level dark branching forces a decay channel that loses visible baryon number and contains a dark particle lighter than the neutron

- Hypothesis: #73 Neutrons decay into the dark ([file](../../hypotheses/073-neutrons-decay-into-the-dark.md), [Lean](../../formal/H073.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [073-a-percent-level-dark-branching-forces-a-decay-channel-that-l-try1.lean](073-a-percent-level-dark-branching-forces-a-decay-channel-that-l-try1.lean)

## Result
In any world where about one percent of neutron decays are dark, some decay channel occurs at a positive rate with two properties:
- none of its visible products carries positive baryon number, so the neutron's unit of baryon number disappears from the visible sector;
- one of its products is a dark-sector particle lighter than the neutron (below 939.565 MeV).

The world's axioms only require baryon number to be conserved in fully visible decays. They never say that any dark species exists or how heavy one would be. Both properties come from the hypothesis.

## How it follows from the hypothesis
1. The total rate and the dark rate are sums of nonnegative rates, so both are nonnegative (`totalRate_nonneg`, `darkRate_nonneg`).
2. Suppose the dark rate were zero. Then the dark branching fraction would be 0/total = 0. That contradicts the hypothesis's lower bound of 1/200, so the dark rate is strictly positive (`darkRate_pos`).
3. Suppose no channel with a positive rate were a dark decay. Then every term in the sum defining the dark rate would be at most 0, so the sum would be at most 0, which contradicts step 2. So some channel `s` has a positive rate, contains a dark particle `i`, and emits no proton (`exists_dark_channel`).
4. Masses are nonnegative, so each product's mass is at most the total mass of the final state (`mass_le_sum`). Energy conservation puts that total below the neutron mass. So every product of `s` is lighter than the neutron, including the dark particle `i`.
5. Take a visible product `j` of `s`. If it had positive baryon number, it would be a visible baryon lighter than the neutron (step 4), and `light_baryon` would make it the proton. But `s` emits no proton, so every visible product has baryon number at most 0.

## Why the hypothesis is needed
Take the sample world with zero dark branching. Its only channel with a positive rate is ordinary beta decay, p e ν̄. That channel has no dark product and includes a visible proton with baryon number 1, so the Result fails. Without dark decays, nothing forces visible baryon number to disappear and nothing forces a light dark particle to exist.

```lean
/-- Some neutron decay channel occurs at a positive rate in which no visible product
carries positive baryon number, and some product is a dark particle lighter than the neutron. -/
def Result (w : World) : Prop :=
  ∃ s : Multiset (Fin w.n), 0 < w.rate s ∧
    (∀ j ∈ s, ¬ w.dark j → w.baryon j ≤ 0) ∧
    ∃ i ∈ s, w.dark i ∧ w.mass i < neutronMass
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**1. MATCH: YES.** The English matches what `Result` says. `Result` asks for a channel with positive rate in which no visible product has positive baryon number and some dark product is lighter than the neutron. The English says the same. Its gloss that "the neutron's unit of baryon number disappears from the visible sector" is also fair: every visible product has baryon number ≤ 0, so the visible total is below 1. One small overstatement: the title says a "percent-level" branching forces this. In fact any positive branching would do. That is a matter of framing, not a false claim.

**2. FROM_WILD: NO.**
- **Only "some dark decays exist" is used.** The proof needs only that the dark rate is positive. The 1/200 bound serves just to rule out zero, and the upper bound of 3/200 is never used. Any dark branching above zero gives the same result, so the "about one percent" part of the hypothesis does no work.
- **The rest is the model's own axioms.** Once some decay is dark, `DarkDecay` gives a dark product and no proton. `energy_cons` with `mass_nonneg` makes every product lighter than the neutron, and `light_baryon` makes any visible light baryon the proton. So the result just restates "dark decays happen" through those axioms.
- **The "no visible baryon" part follows from a definition.** That clause comes from `DarkDecay` requiring no proton plus `light_baryon`.
- **The light dark particle is just energy conservation.** Nothing here touches the wild claim's actual content: the beam/bottle lifetime gap or neutron stars. The derivation is trivial and decorative.

**3. NOVELTY: KNOWN.** Fornal and Grinstein's original paper already requires the dark final state to be lighter than the neutron, with the neutron mass of 939.565 MeV as the upper limit. They also require it to be heavier than about 937.9 MeV so that ⁹Be stays stable. Later work tightens this to 937.993 < m < 939.565 MeV. That the neutron's baryon number leaves the visible sector is the starting premise of the model: the dark particle carries baryon number. The Lean result is weaker than these known bounds, since it has only the upper mass limit and no lower one.

Search: "Fornal Grinstein neutron dark decay dark particle mass range 937.993 939.565 MeV".

Sources:
- [Fornal & Grinstein, arXiv:1801.01124](https://arxiv.org/pdf/1801.01124.pdf)
- [Neutron Dark Decay review, arXiv:2306.11349](https://arxiv.org/pdf/2306.11349)
- [Neutron's Dark Secret, arXiv:2007.13931](https://arxiv.org/pdf/2007.13931)
- [On the possibility to observe neutron dark decay in nuclei, arXiv:1803.01334](https://arxiv.org/pdf/1803.01334)
- [Neutron Dark Decay in Neutron Stars, arXiv:2508.21754](https://arxiv.org/pdf/2508.21754)
- [Neutron Dark Decay and Exotic Compact Objects, arXiv:2602.04477](https://arxiv.org/pdf/2602.04477)

Verdict: not worth keeping.
