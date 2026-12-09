# A one percent dark branching makes neutron decays visibly lose baryon number at least once in 200 decays

- Hypothesis: #73 Neutrons decay into the dark ([file](../../hypotheses/073-neutrons-decay-into-the-dark.md), [Lean](../../formal/H073.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [073-a-one-percent-dark-branching-makes-neutron-decays-visibly-lo-try3.lean](073-a-one-percent-dark-branching-makes-neutron-decays-visibly-lo-try3.lean)

## Result

Look at neutron decays using only the visible (Standard Model) particles in the final state. In any world where the hypothesis holds, the decays whose visible products have total baryon number zero or less (for example n → χ γ, or n → χ e⁺e⁻) make up at least 1/200 of all neutron decays:

τ_bottle⁻¹ = Γ_total ≤ 200 · Γ(visible baryon number ≤ 0).

So a detector that sees only ordinary matter would find baryon number disappearing in at least one decay out of every 200. The hypothesis says nothing about baryon number. This follows only after combining energy conservation, non-negative masses and the rule that the proton is the only visible baryon lighter than the neutron.

## How it follows from the hypothesis

1. `htpos`: the total rate is a sum of non-negative rates. If it were zero, the dark branching would be 0, which is below 1/200. So the total rate is positive.
2. `h2`, `hd`: with a positive total rate, the bound 1/200 ≤ Γ_dark/Γ_total becomes Γ_total ≤ 200 Γ_dark.
3. `mem_le_sum`: masses are non-negative, so any one product's mass is at most the total mass of the final state. Energy conservation then gives each product of an allowed decay a mass below the neutron mass.
4. `key`: take a dark decay with positive rate. Any visible product with positive baryon number would be a visible baryon lighter than the neutron, so by `light_baryon` it would be the proton. But a dark decay emits no proton. So every visible product has baryon number ≤ 0, and by `msum_nonpos` the total visible baryon number is ≤ 0.
5. `ptwise`: from step 4, at each final state the dark-rate indicator is at most the visible-baryon-loss indicator. Zero-rate states contribute 0 on both sides.
6. `hle`: both indicator series are summable because they are bounded by the summable rate. Comparing them term by term gives Γ_dark ≤ Γ(visible baryon ≤ 0).
7. `main`: chaining steps 2 and 6 gives Γ_total ≤ 200 Γ(visible baryon ≤ 0).

## Why the hypothesis is needed

The rules of the World only require baryon number to be conserved in decays that are fully visible. Without dark decays there can be no visible loss of baryon number. In the sample world with no dark branching, the only decay is n → p e⁻ ν̄, whose visible baryon number is 1 (`vb_beta`). So the baryon-loss rate is 0 (`loss_zero`) while the total rate is 1, and Result fails (`needs`). The positive amount of dark decays required by the one percent claim is the only thing that forces a non-zero visible baryon-loss rate, and its size of at least 1/200 comes from the lower edge of that claim.

```lean
-- Net baryon number carried by the visible (non-dark) products of a final state.
open Classical in
def visibleBaryon (w : World) (s : Multiset (Fin w.n)) : ℤ :=
  (s.map (fun i => if w.dark i then 0 else w.baryon i)).sum

-- Total rate of neutron decays whose visible products carry no positive baryon number.
def baryonLossRate (w : World) : ℝ :=
  ∑' s, Set.indicator {s | visibleBaryon w s ≤ 0} w.rate s

-- At least one neutron decay in 200 shows visible baryon number disappearing.
def Result (w : World) : Prop :=
  w.totalRate ≤ 200 * baryonLossRate w
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- MATCH: The English claim matches Result. It says Γ_total ≤ 200·Γ(visible baryon number ≤ 0), in any world where the hypothesis holds. The example n → χ e⁺e⁻ uses a positron, which isn't in the sample world, but it is only an illustration and doesn't make the claim stronger than Result. The line "a detector … would find baryon number disappearing" is a fair reading of "visible baryon number ≤ 0".
- FROM_WILD: The result is mostly a relabelling of the hypothesis. `DarkDecay` is defined to mean "some dark product and no proton." The model also assumes `light_baryon`: the proton is the only visible baryon lighter than the neutron. Put together, any allowed dark decay has visible baryon number ≤ 0 almost by definition, with energy conservation and non-negative masses doing a little bookkeeping. After that, Result is just the lower edge 1/200 ≤ Γ_dark/Γ_total, rewritten as a sum compared term by term. The proof uses the "wild" part, a nonzero dark branching, only to supply that bound. The rest comes from the modelling assumptions and definitions. Its physics content is the trivial fact that a neutron disappearing into a dark state with no baryon looks like baryon-number violation to the visible sector. The hypothesis gets restated rather than giving a non-trivial consequence. Not worth keeping.
- NOVELTY: This is standard and stated openly in the literature. Fornal–Grinstein's dark particle χ must carry baryon number. In the visible sector, n → χγ or n → χ e⁺e⁻ shows up as an apparent baryon-number violation equal to the dark branching ratio. Recent reviews of baryon-number violation call this "apparent BNV": a neutron disappearing into a final state with non-SM particles and no baryons. Search: "Fornal Grinstein neutron dark decay dark particle carries baryon number apparent baryon number violation".
  Sources: [arXiv:1801.01124](https://arxiv.org/pdf/1801.01124v2), [Dark Matter Interpretation of the Neutron Decay Anomaly (OSTI)](https://www.osti.gov/pages/biblio/1436537-dark-matter-interpretation-neutron-decay-anomaly), [BNV review arXiv:2504.16983](https://arxiv.org/pdf/2504.16983), [Fornal BLV2020 slides](https://indico.fnal.gov/event/44269/contributions/190577/attachments/130908/159882/B_Fornal_BLV2020.pdf), [Testing dark decays of baryons in neutron stars](https://ar5iv.labs.arxiv.org/html/1802.08282), [Physics World](https://physicsworld.com/a/neutron-anomaly-might-point-to-dark-matter/)
