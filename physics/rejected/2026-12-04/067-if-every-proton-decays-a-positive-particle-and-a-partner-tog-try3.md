# If every proton decays, a positive particle and a partner together weigh less than the proton

- Hypothesis: #67 Protons decay ([file](../../hypotheses/067-protons-decay.md), [Lean](../../formal/H067.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [067-if-every-proton-decays-a-positive-particle-and-a-partner-tog-try3.lean](067-if-every-proton-decays-a-positive-particle-and-a-partner-tog-try3.lean)

## Result
In any World where protons decay, some species has positive electric charge, and some second species has a mass that, added to the first one's mass, gives less than the proton mass (938.272 MeV). The two species may be the same. So the proton cannot be the lightest positively charged state. More than that, there is a positive state light enough to leave room for at least one more decay product, and that whole pair still fits under the proton's rest energy.

## How it follows from the hypothesis
1. **The total width is positive.** Survival is `exp(-(Γ t))`. Suppose Γ ≤ 0. Then for every t ≥ 0 the exponent is nonnegative, so survival is at least 1. That contradicts survival tending to 0, which forces survival below 1 for all large t. So Γ > 0. (`width_pos`)
2. **There is an open channel.** Γ is a finite sum of nonnegative rates. If every rate were ≤ 0, the sum would be ≤ 0. So some channel F has a positive proton decay rate. (`exists_channel`)
3. **The channel holds a positive product.** Charge is conserved, so the product charges in F add up to the proton charge, 1. If every product had charge ≤ 0, the sum would be ≤ 0. So some product a has positive charge. (`msum_nonpos_int`)
4. **There is a partner.** The decay has at least two bodies, so removing a from F still leaves a product b.
5. **The mass bound.** All masses are nonnegative, so the products' masses add up to at least mass a + mass b (`pair_le`). Kinematics says that sum is below the proton mass. So mass a + mass b < 938.272.

## Why the hypothesis is needed
Take a world whose only species is the proton and which has no decay channels. It meets every modelling assumption. Its proton never decays: the width is 0 and survival stays at 1. The only positive species is the proton itself, and any pair of species weighs 2 × 938.272 MeV, which exceeds the proton mass. So the Result fails there (`needs`). Without proton decay, nothing forces a lighter charged state to exist. The proof uses the "every proton eventually decays" part of the hypothesis, through step 1. It does not use the baryon-number clause.

```lean
/-- There is a positively charged species `a` and a second species `b` (possibly equal to
`a`) whose masses together are below the proton mass of 938.272 MeV. -/
def Result (w : World) : Prop :=
  ∃ a b : Fin w.n, 0 < w.charge a ∧ w.mass a + w.mass b < 938.272
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English says what `Result` says: a positively charged species `a` and a second species `b` (which may be `a`) with mass a + mass b < 938.272. One gloss goes a little beyond `Result` itself: "the proton cannot be the lightest positively charged state." That only follows once you add `mass_nonneg`, which is a modelling assumption. The phrase "room for at least one more decay product" is a loose reading of `b`, not an extra claim. Neither changes the formal content, so I count it as a match.
- **From the wild part.** The wild part of hypothesis #67 is that baryon number is violated. The proof never uses the baryon clause, and the write-up says so. All it takes from the hypothesis is that some proton decay channel has a positive rate. Everything after that is the modelling assumptions of `World` unpacked:
  - charge conservation (`charge_cons`) gives a positive product;
  - `two_body` gives a partner;
  - `kinematic` plus `mass_nonneg` give the mass bound.
- **The hypothesis is used trivially.** The `needs` counterexample is a world with no decays at all. It shows only that some open proton channel is needed, not that anything exotic is. In this toy world, any allowed proton decay forces the same conclusion, baryon-conserving or not. That makes the theorem a restatement of the structure's constraints. Physically it's "a decaying proton must decay into lighter things with total charge +1," which is energy plus charge conservation, not GUT physics.
- **Novelty.** This is textbook. Proton decay needs lighter decay products carrying net +1 charge, and the positron is the standard example (e.g. p → e⁺π⁰). Pop-science explanations of proton stability give exactly this energy-and-charge argument, with baryon-number violation as the separate, nontrivial ingredient.
- **Searches.** One query: "proton stability charge conservation lightest positively charged particle positron proton decay requires lighter charged particle".
- **Verdict.** Not worth keeping. The result is trivial, it leaves out the wild part (baryon violation), and it's well known.

Sources:
- [Big Think: Is the proton stable or unstable?](https://bigthink.com/starts-with-a-bang/proton-stable-or-unstable/)
- [Big Think: How certain are we that protons don't decay?](https://bigthink.com/starts-with-a-bang/how-certain-are-we-that-protons-dont-decay/)
- [Matt Strassler: Most particles decay, yet some don't](https://profmattstrassler.com/articles-and-posts/particle-physics-basics/why-do-particles-decay/most-particles-decay-yet-some-dont/)
- [Big Think: Will protons last forever?](https://bigthink.com/hard-science/will-protons-last-forever-why-scientists-are-searching-for-signs-of-decay/)
