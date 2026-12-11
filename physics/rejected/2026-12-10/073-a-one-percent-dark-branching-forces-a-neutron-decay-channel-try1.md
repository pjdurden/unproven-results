# A one percent dark branching forces a neutron decay channel that loses visible baryon number to a sub-neutron-mass dark particle

- Hypothesis: #73 Neutrons decay into the dark ([file](../../hypotheses/073-neutrons-decay-into-the-dark.md), [Lean](../../formal/H073.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [073-a-one-percent-dark-branching-forces-a-neutron-decay-channel-try1.lean](073-a-one-percent-dark-branching-forces-a-neutron-decay-channel-try1.lean)

## Result
In every World where the Hypothesis holds, the free neutron has a decay channel with a positive rate that has two properties:

1. it contains a dark particle lighter than the neutron (below 939.565 MeV);
2. none of its visible products carries positive baryon number.

To an observer who sees only the visible sector, baryon number is not conserved in this channel. A neutron (baryon number 1) turns into visible debris with total baryon number at most 0. The missing unit has to be carried off by a dark species light enough to be produced.

## How it follows from the hypothesis
1. The Hypothesis gives `1/200 ≤ darkRate / totalRate`. If `darkRate = 0` the branching ratio would be 0. So `darkRate ≠ 0`.
2. The dark rate is the sum over final states of `indicator {DarkDecay} rate`. If every term were zero, the sum would be zero (`tsum_congr`, `tsum_zero`). So some final state `s` has a nonzero indicator term.
3. Expanding the indicator gives two facts. First, `s` is a dark decay: it contains a dark `i` and no proton. Second, `rate s ≠ 0`, and because rates are nonnegative, `rate s > 0`.
4. Energy conservation gives `Σ_{s} mass < m_n`. Masses are nonnegative, so each single product's mass is at most this sum (helper lemmas `sum_nonneg'` and `mem_le_sum'`, proved by multiset induction). So every product of `s`, including the dark `i`, is lighter than the neutron.
5. Take any visible product `j` of `s`. Suppose it had positive baryon number. It is lighter than the neutron (step 4), so the `light_baryon` axiom says it is the proton. But `s` contains no proton (step 3). So every visible product has baryon number `≤ 0`.

## Why the hypothesis is needed
Take the sample world with zero dark branching, `sample 0`. There the only final state with positive rate is ordinary beta decay `{p, e, ν̄}`. That state contains the proton, which is visible and has baryon number 1, so no channel loses visible baryon number and Result fails. The conclusion depends on the dark branching being nonzero, which is exactly what the one percent claim provides.

```lean
/-- Some decay channel with positive rate contains a dark particle lighter than the
neutron, while none of its visible products carries positive baryon number. -/
def Result (w : World) : Prop :=
  ∃ s : Multiset (Fin w.n), 0 < w.rate s ∧
    (∃ i ∈ s, w.dark i ∧ w.mass i < neutronMass) ∧
    ∀ i ∈ s, ¬ w.dark i → w.baryon i ≤ 0
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The numbered claims (1) and (2) in the English match `Result`. But the English also says more than `Result` does. (a) "The missing unit has to be carried off by a dark species." `Result` says nothing about the dark particle's baryon number, and the model sets no rule for baryon number in mixed visible+dark states (`baryon_cons` only covers purely visible final states). So that sentence is not what was proved. (b) The headline says "A one percent dark branching forces…". The proof only uses `darkRate ≠ 0`, so any positive branching gives the same result. The "one percent" framing is misleading. (c) "Total visible baryon number at most 0" is a fair consequence, but it is a gloss and not the stated `Result`. The rule says to answer NO when unsure, so the answer is NO.
- **FROM_WILD:** The proof does not use the wild part of the hypothesis. The steps are:
  - the 1/200 lower bound gives `darkRate ≠ 0`;
  - so some channel with positive rate satisfies `DarkDecay`, which by definition means it contains a dark particle and no proton;
  - `energy_cons` plus `mass_nonneg` make every product lighter than m_n;
  - `light_baryon`, a modelling axiom, makes every light visible particle with positive baryon number a proton, and the channel has none.
  
  So `Result` is just the definition of `DarkDecay` unpacked through two modelling axioms. The "≈1%" magnitude, which is the actual wild content and the part tied to the beam/bottle gap, never enters. The upper bound 3/200 is never used. The lower bound is used only as "nonzero". The "Why the hypothesis is needed" counterexample (`sample 0`) only shows that *some* dark decay is required, which is true by definition.
- **NOVELTY:** This is the starting point of Fornal–Grinstein, not a consequence of it. Their paper requires a dark final state χ (+γ, e⁺e⁻, or φ) that carries baryon number B=1, with 937.900 MeV < m_χ < 939.565 MeV. That is stronger than what is proved here: they also give a lower bound from proton/⁹Be stability and assign the baryon number to χ explicitly.
- **Verdict:** Not worth keeping. It is a definitional unpacking that ignores the 1% magnitude and restates the known premise of the original paper in weaker form.
- Search: "Fornal Grinstein neutron dark decay dark particle mass below neutron mass baryon number carried by dark particle". Sources: [arXiv 1801.01124](https://arxiv.org/pdf/1801.01124v2), [OSTI PRL record](https://www.osti.gov/pages/biblio/1436537-dark-matter-interpretation-neutron-decay-anomaly), [Fornal BLV2020 slides](https://indico.fnal.gov/event/44269/contributions/190577/attachments/130908/159882/B_Fornal_BLV2020.pdf), [arXiv 2203.02758](https://arxiv.org/pdf/2203.02758), [Cornell Dark Neutron talk](https://conferences-dev.lbl.gov/event/137/contributions/458/attachments/370/1836/21-0-Cornell_Dark_Neutron.pdf), [Neutron's Dark Secret review](https://ar5iv.arxiv.org/html/2007.13931).
