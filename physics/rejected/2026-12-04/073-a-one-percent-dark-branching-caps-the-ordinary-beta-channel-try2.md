# A one percent dark branching caps the ordinary beta channel at 99.5 percent of neutron decays

- Hypothesis: #73 Neutrons decay into the dark ([file](../../hypotheses/073-neutrons-decay-into-the-dark.md), [Lean](../../formal/H073.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [073-a-one-percent-dark-branching-caps-the-ordinary-beta-channel-try2.lean](073-a-one-percent-dark-branching-caps-the-ordinary-beta-channel-try2.lean)

## Result
Take any world in which about one percent of neutron decays are dark. In that world the exclusive Standard Model channel n → p e⁻ ν̄ has a rate of at most 199/200 of the total neutron decay rate:

Γ(n → p e⁻ ν̄) ≤ (199/200) · Γ_total.

The total rate is the one a bottle measures. So the partial lifetime of the beta channel, 1/Γ(n → p e⁻ ν̄), is at least (200/199) times the bottle lifetime. This is the quantity predicted from V_ud and g_A in the Standard Model. Without a dark sector, nothing forces the beta channel's share of decays below 100 percent.

## How it follows from the hypothesis
1. The ordinary beta final state {p, e⁻, ν̄} contains a proton. By definition a dark decay emits no proton, so this channel is never a dark decay (`beta_not_dark`).
2. For each final state s, the dark-indicator rate of s plus the beta-only rate of s is at most rate(s). If s is the beta state, its dark indicator is zero by step 1. If s is any other state, the beta term is zero and the indicator is at most the rate (`pointwise`).
3. The indicator function is summable with sum darkRate. The beta-only function is a single spike with sum Γ_β. The full rate function has sum totalRate. Comparing the sums (`hasSum_le`) gives darkRate + Γ_β ≤ totalRate. Comparing with the zero function gives darkRate ≥ 0.
4. Since Γ_β > 0 (ordinary beta decay occurs), totalRate > 0. This means darkRate = darkBranching · totalRate.
5. The hypothesis gives darkBranching ≥ 1/200. So darkRate ≥ totalRate/200, and by step 3, Γ_β ≤ totalRate − totalRate/200 = (199/200) · totalRate.

## Why the hypothesis is needed
Take the sample world with dark branching 0. Its only channel is ordinary beta decay, so Γ_β = Γ_total = 1, and 1 ≤ 199/200 is false. So without a dark channel carrying a fixed fraction of the width, the beta channel can carry every decay. The bound comes entirely from the dark branching fraction of at least about half a percent.

```lean
/-- The ordinary three-body beta final state p e⁻ ν̄. -/
def betaS (w : World) : Multiset (Fin w.n) := {w.proton, w.electron, w.antineutrino}

/-- The exclusive Standard Model beta channel carries at most 99.5 percent of the
total neutron decay rate. -/
def Result (w : World) : Prop :=
  w.rate (betaS w) ≤ 199 / 200 * w.totalRate
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The headline claim is exactly what Result states: Γ(n→p e⁻ ν̄) ≤ (199/200)·totalRate. The restatement as "partial lifetime ≥ (200/199) × bottle lifetime" is equivalent, since bottleLifetime = 1/totalRate and both rates are positive. Two lines go beyond what Lean proves. "This is the quantity predicted from V_ud and g_A" is commentary that Lean does not formalise. "Without a dark sector, nothing forces…" is only backed by the single dark-branching-0 sample world, which is fine as a non-triviality witness. Neither line makes the core claim bigger, so I accept the match, with a small deduction for the extra commentary.
- **FROM_WILD: NO.** The Result is just the definition of a branching fraction plus the fact that branching fractions add up to at most 1:
  - The beta channel contains a proton, and by definition a DarkDecay has no proton, so the beta channel is never a dark decay.
  - So Γ_β + Γ_dark ≤ Γ_total. With Γ_dark/Γ_total ≥ 1/200, this gives Γ_β ≤ (199/200)·Γ_total.
  - None of the physics in the model is used: energy, charge, spin and baryon conservation, the masses, light_baryon, and the beam/bottle definitions all go unused. Only the lower bound 1/200 of the hypothesis is used; the upper bound 3/200 never is.
  - So this is "if at least x% of decays are dark, at most (100−x)% are this one non-dark channel." That is an arithmetic restatement of the hypothesis, not a consequence that depends on dark decays existing in any real sense. It is also weaker than the standard literature consequence, which concerns Br(n→p+anything) and the beam/bottle ratio. The model defines beamLifetime and protonRate for that purpose, and the Result doesn't use them.
- **NOVELTY: KNOWN.** Fornal and Grinstein state outright that a roughly 1% dark branching means Br(n→p+anything) ≈ 99%, and τ_beam = τ_bottle / Br(n→p+X). The exclusive-channel cap follows immediately and is less informative.
- **Search:** "Fornal Grinstein neutron dark decay branching fraction 1% beam bottle lifetime Br(n→p+anything)".
- **Verdict:** not worth keeping. It's a tautology of how branching fractions are defined.

Sources:
- [arXiv:1801.01124 (Fornal & Grinstein)](https://arxiv.org/pdf/1801.01124v2)
- [arXiv:1811.03086 (Dark Side of the Neutron?)](https://arxiv.org/pdf/1811.03086)
- [arXiv:2306.11349](https://web3.arxiv.org/pdf/2306.11349)
- [Neutron's Dark Secret review, ar5iv 2007.13931](https://ar5iv.arxiv.org/html/2007.13931)
