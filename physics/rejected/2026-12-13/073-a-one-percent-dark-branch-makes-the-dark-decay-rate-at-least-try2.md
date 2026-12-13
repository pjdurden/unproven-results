# A one-percent dark branch makes the dark decay rate at least 1/199 of the ordinary beta-decay rate

- Hypothesis: #73 Neutrons decay into the dark ([file](../../hypotheses/073-neutrons-decay-into-the-dark.md), [Lean](../../formal/H073.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [073-a-one-percent-dark-branch-makes-the-dark-decay-rate-at-least-try2.lean](073-a-one-percent-dark-branch-makes-the-dark-decay-rate-at-least-try2.lean)

## Result
Take any world that obeys the stated conservation laws and in which the dark branching fraction rounds to one percent. In that world the rate of the single channel n → p e⁻ ν̄ is at most 199 times the total rate of dark decays:

Γ(n → p e⁻ ν̄) ≤ 199 · Γ_dark.

If the beta channel accounts for nearly all of the roughly 1/879 s⁻¹ decay width, this gives Γ_dark ≳ 5.7 × 10⁻⁶ s⁻¹ in absolute terms. That number depends only on the conservation laws and the one-percent figure. It does not depend on any particular dark-sector model.

The bound 199 is sharper than the 200 that comes from simply comparing the beta rate with the total rate. The difference comes from an exact accounting identity. The conservation laws force every proton-free decay to be a dark decay, so the total rate splits exactly into the proton-emitting rate plus the dark rate.

## How it follows from the hypothesis
1. **Every proton-free channel is dark** (`proton_free_dark`). Take a channel with positive rate and no proton in it, and suppose it had no dark product. Then visible baryon conservation gives a total baryon number of 1. A sum of integers that are all ≤ 0 is ≤ 0 (`bsum_nonpos`), so some product has positive baryon number. Masses are nonnegative, so that product's mass is at most the sum of the masses (`mass_le_sum`). Energy conservation puts that sum below the neutron mass. Because the product is visible, `light_baryon` says it must be the proton, which contradicts the assumption. So the channel contains a dark particle and no proton: it is a `DarkDecay`.
2. **Splitting each channel** (`rate_split`). For every final state s, rate(s) equals its proton-indicator part plus its dark-indicator part. If s contains a proton, the dark part is zero. If s has no proton and zero rate, both sides are zero. If s has no proton and positive rate, step 1 puts s in the dark part.
3. **Summability** (`ind_nonneg`, `ind_le`, `summable_ind`). Each indicator function lies between 0 and the rate, so it is summable.
4. **The exact identity**. Adding the two HasSum statements and using step 2 gives totalRate = protonRate + darkRate.
5. **The beta channel is part of the proton rate**. The beta final state contains the proton and every term in the sum is nonnegative, so rate{p, e, ν̄} ≤ protonRate.
6. **Using one percent**. The total rate is positive, because it is at least the beta rate. The hypothesis gives darkRate ≥ totalRate/200. With step 4 this means protonRate ≤ 199 · darkRate, and step 5 finishes the proof.

## Why the hypothesis is needed
The sample world with dark branching 0 satisfies every conservation law. In it the beta rate is 1 and the dark rate is 0, so 1 ≤ 199 · 0 fails. The lower edge of the one-percent window sets the constant: a branching of b gives the bound (1 − b)/b, and this equals 199 only at b = 1/200. A smaller nonzero dark branching gives a weaker bound.

```lean
/-- The rate of ordinary beta decay n → p e⁻ ν̄ is at most 199 times the total dark decay rate. -/
def Result (w : World) : Prop :=
  w.rate {w.proton, w.electron, w.antineutrino} ≤ 199 * w.darkRate
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: **Match.** The English headline says Γ_dark ≥ Γ(n→peν̄)/199. That is the same inequality as `Result`. The extra material in the English is either commentary (the 199 vs 200 remark, the accounting identity) or a conditional numeric example (≈5.7×10⁻⁶ s⁻¹, from 1/879 s⁻¹ divided by about 200). The numeric example is not part of `Result`, but it is labelled as an illustration, so it doesn't count as overclaiming. One small nit: if the dark branch is 1%, beta is about 99% of the total width, not "nearly all". This barely changes the number.

**From the wild part: no.** `Result` just restates the hypothesis's lower edge, darkRate ≥ totalRate/200, in a slightly different form:
- Going from 200 to 199 uses only the identity totalRate = protonRate + darkRate.
- That identity comes entirely from the model's own assumptions: `light_baryon`, `baryon_cons`, `energy_cons`, `mass_nonneg`, and the way `DarkDecay` is defined.
- The rest is the observation that one channel's rate is at most the sum over all channels.

None of this needs physics beyond the definition of a branching fraction and rearranging Γ_dark/Γ_tot ≥ 1/200. So `Result` is a weakened form of the hypothesis, not a consequence that depends on the wild idea. Even the "derived" identity Γ_tot = Γ_{p+X} + Γ_{no p} is built into how Fornal and Grinstein set up the problem.

**Novelty: known.** Fornal and Grinstein state Br(n→p+anything) ≈ 0.99 and Br(n→no p) ≈ 0.01. That gives a dark-to-proton rate ratio of about 1/99, which is stronger than and already includes the 1/199 bound. Searched for: "neutron dark decay branching ratio 1% Fornal Grinstein dark decay rate beta decay rate ratio".

Verdict: not worth keeping. It is definitional bookkeeping on the hypothesis, the hypothesis does nothing more than supply a number, and the content is already in the source papers.

Sources:
- [arXiv:1801.01124 (Fornal & Grinstein 2018)](https://arxiv.org/abs/1801.01124)
- [arXiv:2007.13931 review](https://ar5iv.arxiv.org/html/2007.13931)
- [arXiv:2306.11349 (Fornal 2023)](https://web3.arxiv.org/pdf/2306.11349)
- [arXiv:2509.25838](https://arxiv.org/pdf/2509.25838)
