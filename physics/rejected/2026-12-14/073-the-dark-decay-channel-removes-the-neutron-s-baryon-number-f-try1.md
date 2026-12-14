# The dark decay channel removes the neutron's baryon number from the visible world

- Hypothesis: #73 Neutrons decay into the dark ([file](../../hypotheses/073-neutrons-decay-into-the-dark.md), [Lean](../../formal/H073.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [073-the-dark-decay-channel-removes-the-neutron-s-baryon-number-f-try1.lean](073-the-dark-decay-channel-removes-the-neutron-s-baryon-number-f-try1.lean)

## Result
If about one percent of neutron decays are dark, then at least one decay channel has a positive rate and has these properties:
1. It emits a dark particle lighter than the neutron (below 939.565 MeV).
2. None of its visible products carries positive baryon number.

So every visible product of that channel is a lepton, a photon-like particle or an antibaryon. The neutron's unit of baryon number does not appear anywhere in the visible final state. If baryon number is conserved overall, the dark sector must carry it, which makes the dark particle a "dark baryon". This conclusion uses only the rate assumption and kinematics. It is not assumed separately.

## How it follows from the hypothesis
1. The hypothesis gives a dark branching fraction of at least 1/200, so the fraction is positive. Suppose no channel that has a dark product and no proton had a positive rate. Rates are nonnegative, so every term of the dark-rate sum would be zero. The dark rate would then be 0, and so would the branching fraction, which is a contradiction. So some channel `s` has a positive rate, contains a dark particle `i`, and contains no proton (`exists_dark_channel`).
2. Masses are nonnegative, so each product's mass is at most the total mass of the final state (`mass_le_sum`).
3. Energy conservation says the total mass of `s` is below the neutron mass. By step 2, every product of `s` is lighter than the neutron, and that includes the dark particle `i`.
4. Suppose a visible product `j` of `s` had positive baryon number. By step 3 it is lighter than the neutron. The `light_baryon` field says the proton is the only visible baryon lighter than the neutron, so `j` would have to be the proton. But `s` contains no proton. So every visible product has baryon number at most 0.

## Why the hypothesis is needed
Take the sample world with dark branching 0. Its only channel with a positive rate is ordinary beta decay `{p, e, ν̄}`, which has no dark product, so the Result fails there (`needs`). Steps 2 to 4 only say something once the hypothesis supplies a dark channel with a positive rate.

```lean
/-- Some neutron decay channel with positive rate emits a dark particle lighter than the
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
**MATCH.** The headline of the English and points 1–2 match `Result`: there is a channel with positive rate, it has a dark product lighter than 939.565 MeV, and every visible product has baryon number ≤ 0. The prose then claims more than `Result` says:
- "If baryon number is conserved overall, the dark sector must carry it, which makes the dark particle a 'dark baryon'." `World` has no overall baryon-conservation field. `baryon_cons` only covers purely visible final states, and `Result` never mentions the dark particle's baryon number. Nothing formal backs this sentence.
- "Uses only the rate assumption and kinematics" is wrong. The proof depends on modelling choices: `light_baryon`, and the definition of `DarkDecay`, which leaves out the proton by construction.

Since the question was "exactly, no more", this is a NO.

**FROM_WILD.** The "≈1%" part of the hypothesis does no work. The proof only needs darkRate > 0, so 10⁻¹⁰ would do just as well. The non-trivial content comes from the modelling assumptions:
- `DarkDecay` is defined to require that the proton is absent from the final state.
- `light_baryon` says no visible baryon other than the proton is lighter than the neutron.
- `energy_cons` together with nonnegative masses puts every product below m_n.

So `Result` is "a positive sum has a positive term" plus unpacking definitions. Also, the "beam vs bottle lifetime gap", which is the physical point of the hypothesis, is never touched: `beamLifetime`/`bottleLifetime` are defined but unused. The hypothesis is decorative here, and the result is a tautology of the encoding.

**NOVELTY.** This is the founding premise of Fornal & Grinstein (PRL 120, 191801, 2018; arXiv:1801.01124). Their model has a dark fermion χ carrying baryon number, n → χγ / χφ / χe⁺e⁻, with m_χ below m_n and above a stability bound near m_p + m_e. It is restated in later reviews and the neutron-star follow-ups (e.g. arXiv:1802.08282).

Search: "Fornal Grinstein neutron dark decay dark particle baryon number mass …"
- https://arxiv.org/abs/1801.01124
- https://ar5iv.arxiv.org/html/1801.01124
- https://www.osti.gov/pages/biblio/1436537-dark-matter-interpretation-neutron-decay-anomaly
- https://ar5iv.labs.arxiv.org/html/1802.08282
- https://indico.fnal.gov/event/44269/contributions/190577/attachments/130908/159882/B_Fornal_BLV2020.pdf

**Verdict: discard.** It overclaims, the result is a tautology of the encoding, and it is already in the original paper.
