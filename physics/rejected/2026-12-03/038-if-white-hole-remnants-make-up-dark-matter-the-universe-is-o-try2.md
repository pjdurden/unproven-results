# If white-hole remnants make up dark matter, the universe is older than 5120π·10^18 Planck times

- Hypothesis: #38 White-hole remnants are dark matter ([file](../../hypotheses/038-white-hole-remnants-are-dark-matter.md), [Lean](../../formal/H038.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [038-if-white-hole-remnants-make-up-dark-matter-the-universe-is-o-try2.lean](038-if-white-hole-remnants-make-up-dark-matter-the-universe-is-o-try2.lean)

## Result
Under the Rovelli–Vidotto hypothesis, the present age of the universe must satisfy

t_univ > 5120 π · 10^18 · t_P ≈ 1.6 × 10^22 t_P ≈ 9 × 10^-22 s.

The observed dark matter is at least 1% remnants. Every remnant comes from a primordial hole that has already finished Hawking evaporation. Primordial holes start at no less than 10^6 Planck masses, so the fastest one takes at least 5120 π t_P (10^6)^3 to evaporate. A universe younger than that could not contain any remnant, so it could not contain this dark matter. The bound is far below the real age of the universe, so it is a consistency condition and not a sharp prediction. It ties a property of dark matter today (it is there) to a minimum cosmic age, and it does that through the evaporation law and the condition that the holes started large.

## How it follows from the hypothesis
1. **Evaporation floor (lemma `evap_lower`).** Because every hole is macroscopic, m0/m_P ≥ 10^6. So (m0/m_P)^3 ≥ 10^18, and every species takes at least 5120 π · 10^18 · t_P to evaporate.
2. **Remnants exist.** The hypothesis gives ρ_rem ≥ ρ_DM/100, and ρ_DM > 0, so ρ_rem > 0.
3. **Some species contributes.** ρ_rem is a finite sum, and it is not zero. So at least one term is not zero (`Finset.exists_ne_zero_of_sum_ne_zero`).
4. **That species has evaporated.** A term that is not zero must sit in the "then" branch of its `if`. If the condition failed, the term would be 0. So that species has evapTime < t_univ.
5. **Combine.** Step 1 and step 4 give 5120 π · 10^18 · t_P ≤ evapTime < t_univ.

## Why the hypothesis is needed
The model by itself puts no lower limit on t_univ. Take the world `wNo`, where holes leave no remnant, and set t_univ = 1 t_P. Then 5120 π · 10^18 · t_P < t_univ is false, so the Result fails. The bound appears only when dark matter is required to include remnants of holes that have finished evaporating. That is the core of the hypothesis: the dark matter is old black holes that have run their course.

```lean
/-- Remnant dark matter forces a minimum cosmic age: the universe must be
older than the evaporation time of the lightest allowed primordial hole,
5120 π t_P (10^6)^3. -/
def Result (w : World) : Prop :=
  5120 * Real.pi * 10 ^ 18 * w.tP < w.tUniv
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** `Result` says only `5120·π·10^18·t_P < t_univ`. The English headline says the same, and 5120π·10^18 ≈ 1.6×10^22 t_P ≈ 9×10^-22 s is right. The prose around it explains the bound and claims nothing beyond `Result`. The "Why the hypothesis is needed" counterexample changes t_univ to 1 t_P inside `wNo`. That world isn't defined anywhere, but the claim is only that some world exists where `Result` fails, and that is plainly true.

- **From the wild part: no.** The proof uses only two things from `Hypothesis`: ρ_rem ≥ ρ_DM/100, and ρ_DM > 0. Together they say some species has a nonzero remnant term. Because `rhoRem` is defined with the `evaporated i` condition built in, a nonzero term means some hole has evapTime < t_univ. The `macroscopic` modelling assumption plus the standard Hawking law then give the bound.
  - None of the wild content is used: tunnelling into a white hole, Planck-mass remnants, lifetime scaling as (m/m_P)^4, interior volume of at least 10^24 l_P^3, zero cross-section, and the "dark matter is old black holes running backwards" idea. Not one of these fields appears in the argument.
  - The same theorem would hold for any hypothesis of the form "some dark matter is remnants of evaporated primordial black holes": stable Planck relics (MacGibbon 1987), Planck stars, or any relic at all. It amounts to "if something has finished evaporating, the universe is older than the shortest possible evaporation time". The minimum time comes from the cutoff the model put in by hand (10^6 m_P) and from how `rhoRem` was written, not from the physics.
  - So the hypothesis is used in a trivial, decorative way, and the result is basically a restatement of how the model was set up.

- **Physics value.** The bound is about 10^-21 s, while the universe is about 4×10^17 s old, so it is roughly 38 orders of magnitude from mattering. It gives no constraint, no prediction and no test. The 10^6 m_P floor is arbitrary, and choosing a different floor moves the bound wherever you like.

- **Novelty.** This is standard primordial-black-hole lore, stated the other way round. Holes lighter than about 5×10^14 g are the ones that have finished evaporating by today, and remnant/relic dark matter needs holes that have already evaporated. Both points go back to MacGibbon 1987 (Nature 329, 308) and appear in the reviews by Carr et al. The "minimum age" version is a trivial corollary of the evaporation time.

- **Verdict: not worth keeping.**

Sources:
- [MacGibbon 1987, Nature 329, 308](https://www.nature.com/articles/329308a0.pdf)
- [Carr et al., PBHs as Dark Matter, arXiv:1607.06077](https://arxiv.org/pdf/1607.06077)
- [Carr & Kühnel, Recent Developments, arXiv:2006.02838](https://arxiv.org/pdf/2006.02838)
- [Lehmann et al., Direct detection of PBH relics, arXiv:1906.06348](https://arxiv.org/pdf/1906.06348)
- [Carr, PBHs: do they exist and are they useful?, astro-ph/0511743](https://arxiv.org/pdf/astro-ph/0511743)
- [Rovelli & Vidotto, arXiv:1805.03872](https://arxiv.org/abs/1805.03872)
