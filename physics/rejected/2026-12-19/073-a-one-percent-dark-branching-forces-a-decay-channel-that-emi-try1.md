# A one percent dark branching forces a decay channel that emits no visible baryon

- Hypothesis: #73 Neutrons decay into the dark ([file](../../hypotheses/073-neutrons-decay-into-the-dark.md), [Lean](../../formal/H073.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [073-a-one-percent-dark-branching-forces-a-decay-channel-that-emi-try1.lean](073-a-one-percent-dark-branching-forces-a-decay-channel-that-emi-try1.lean)

## Result
Some decay channel of the free neutron has nonzero rate, contains a dark particle lighter than the neutron, and emits no visible particle with positive baryon number. Every visible product of that channel has baryon number zero or less. So in this channel the neutron's unit of baryon number leaves the visible world completely. Each visible decay must conserve baryon number, but here baryon number is visibly not conserved.

## How it follows from the hypothesis
1. (`mem_mass_lt`) In any channel with nonzero rate, every product is lighter than the neutron. The channel's total mass is below the neutron mass (energy conservation), and all masses are nonnegative, so no single product can weigh more than the total.
2. (`result_of_dark`) Take a dark decay channel with nonzero rate. It contains a dark particle, and by step 1 that particle is lighter than the neutron. Now suppose a visible product had positive baryon number. By step 1 it is lighter than the neutron, so the light-baryon axiom says it is the proton. But a dark decay contains no proton, which is a contradiction. So every visible product has baryon number at most zero.
3. (`main`) Suppose no channel has these properties. Then step 2 means every dark decay channel has rate zero, so every term in the dark-rate sum is zero. That makes the dark rate zero and the dark branching fraction 0 / total = 0. This contradicts the hypothesis's lower bound of 1/200.

## Why the hypothesis is needed
Take the sample world with dark branching 0. Its only channel with nonzero rate is ordinary beta decay, p e ν̄. That channel emits the visible proton, which has baryon number 1, and it has no dark product. The dark channel there has rate zero. So no channel fits the description and Result fails (`needs`). Without a nonzero dark fraction, nothing makes such a channel exist.

```lean
/-- Some decay channel with nonzero rate contains a dark particle lighter than the neutron,
and none of its visible products carries positive baryon number. -/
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

**MATCH: NO.** The English says more than the Lean `Result` does, in two places:
- **The title says "emits no visible baryon."** `Result` only requires every visible product to have baryon ≤ 0. Visible antibaryons, with negative baryon number, are still allowed. "No visible baryon" is the stronger claim.
- **"Baryon number is visibly not conserved" / "leaves the visible world completely."** `Result` never states anything about the total baryon number of the channel. The reading only works if you add the unstated step "sum ≤ 0 ≠ 1". It is a reasonable gloss, but it is not what was formalized.

The core "## Result" sentence (nonzero rate, a dark particle lighter than the neutron, visible baryon ≤ 0) does match.

**FROM_WILD: NO.** The proof uses the hypothesis only as "darkRate ≠ 0". The 1% value and the upper bound of 3/200 play no part; any branching above zero gives the same result. The rest comes from modelling choices made by hand:
- `DarkDecay` is defined to exclude the proton.
- `light_baryon` makes the proton the only visible baryon lighter than the neutron.
- `energy_cons` plus nonnegative masses make every product lighter than the neutron.
- `baryon_cons` only constrains purely visible decays, so dark decays are free to violate it.

With those definitions, "some dark channel has nonzero rate" turns into `Result` just by unfolding them. Nothing depends on the lifetime anomaly, on the specific fraction, or on any physics beyond the axioms. The claim "the hypothesis is needed" only shows that b = 0 fails, which is trivial.

**NOVELTY: KNOWN.** Fornal and Grinstein's framework already requires the dark final state to carry the neutron's baryon number. The dark particle χ has B = 1, and its mass must be below m_n; their paper gives a window just under 939.565 MeV. Their channels n → χγ, χe⁺e⁻ and χφ are exactly "a dark particle lighter than the neutron, with no visible baryon." Follow-up neutron-star papers rely on χ carrying baryon number.

Search: "Fornal Grinstein neutron dark decay dark particle carries baryon number mass…" (standard mode).

Verdict: not worth keeping. It is an unfolding of the definitions, it uses only branching > 0, and the content is standard in the source paper.

Sources:
- [arXiv:1801.01124 (Fornal & Grinstein)](https://arxiv.org/pdf/1801.01124.pdf)
- [OSTI: Dark Matter Interpretation of the Neutron Decay Anomaly](https://www.osti.gov/pages/biblio/1436537-dark-matter-interpretation-neutron-decay-anomaly)
- [Fornal, BLV2020 slides](https://indico.fnal.gov/event/44269/contributions/190577/attachments/130908/159882/B_Fornal_BLV2020.pdf)
- [Neutron's Dark Secret (review, arXiv:2007.13931)](https://ar5iv.arxiv.org/html/2007.13931)
- [Consequences of neutron decay inside neutron stars (arXiv:2203.02758)](https://arxiv.org/pdf/2203.02758)
