# If white-hole remnants are the dark matter, the universe is older than 5120π·10^18 Planck times and Hawking radiation carried away at least 999 times the dark-matter density

- Hypothesis: #38 White-hole remnants are dark matter ([file](../../hypotheses/038-white-hole-remnants-are-dark-matter.md), [Lean](../../formal/H038.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [038-if-white-hole-remnants-are-the-dark-matter-the-universe-is-o-try3.lean](038-if-white-hole-remnants-are-the-dark-matter-the-universe-is-o-try3.lean)

## Result
Suppose the hypothesis holds in a world. Then two things follow:

1. **Age bound.** The universe is older than 5120 π · 10^18 Planck times, which is about 1.6 · 10^22 t_P. The remnant scenario cannot work any earlier in cosmic history, because before then no macroscopic primordial hole could have finished evaporating.
2. **Radiation budget.** Take the evaporated species. Their mass lost to Hawking radiation is `radiatedDens`, the sum over evaporated species of number density times (initial mass minus end-state mass), counted per today's comoving volume. This is at least 999 times the observed dark-matter density.

So the dark matter we see would be the leftover of a population that sent into Hawking radiation about a thousand times its present mass. The universe had to absorb that energy injection. This links the "untestable" remnant hypothesis to constraints on evaporation products.

## How it follows from the hypothesis
1. **Lower bound on evaporation time.** Every primordial hole is macroscopic, so m0/m_P ≥ 10^6. Cubing gives evapTime ≥ 5120 π t_P · 10^18 (`evap_lower`).
2. **Per-species comparison.** Take a species that has evaporated. By the hypothesis it is a white hole that survives today, so it counts in `rhoRem`. Its remnant mass satisfies M ≤ 10 m_P, so 100000·M ≤ 10^6 m_P ≤ m0. That gives m0 − M ≥ 99999·M. Multiplying by the number density shows that the radiated term is at least 99999 times the remnant term. A species that has not evaporated contributes 0 to both sums.
3. **Summing.** Summing over the species gives radiatedDens ≥ 99999·rhoRem.
4. **Using the dark-matter share.** The hypothesis says rhoRem ≥ rhoDM/100. So radiatedDens ≥ 999.99·rhoDM ≥ 999·rhoDM.
5. **Age bound.** Since rhoDM > 0, step 4's premise gives rhoRem > 0. So some term of the `rhoRem` sum is nonzero, and that species has evaporated: evapTime < tUniv. Step 1 then gives tUniv > 5120 π · 10^18 t_P.

## Why the hypothesis is needed
Without the hypothesis, a world can contain no evaporated holes at all. Take a world with no black-hole species and a universe 1 Planck time old. There, radiatedDens = 0 < 999·rhoDM, and the age bound also fails. Both conclusions depend on the dark matter actually being remnants: that is what forces at least one macroscopic hole to have evaporated, and every remnant to come from a mass at least 10^5 times larger.

```lean
open Classical in
/-- Present (comoving) mass density radiated away in Hawking radiation by the
species that have finished evaporating: initial mass minus end-state mass. -/
def radiatedDens (w : World) : ℝ :=
  ∑ i ∈ Finset.range w.n,
    if w.evaporated i then w.numDens i * (w.m0 i - w.remMass i) else 0

def Result (w : World) : Prop :=
  5120 * Real.pi * 10 ^ 18 * w.tP < w.tUniv ∧
  999 * w.rhoDM ≤ radiatedDens w
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English matches `Result`: the universe is older than 5120π·10^18 t_P (about 1.6·10^22 t_P), and radiatedDens ≥ 999·rhoDM. The extra lines about the universe having to "absorb that energy injection" and links to "constraints on evaporation products" are commentary, not part of the claim. One thing a hostile reader would flag: radiatedDens is a comoving mass budget, initial mass minus remnant mass times today's number density. It is not a physical energy density of radiation today, because Hawking radiation redshifts. The English mostly says this ("counted per today's comoving volume"), but "Hawking radiation carried away 999× the dark-matter density" invites the wrong reading.
- **From the wild part.** The proof uses only three inputs:
  - the remnant mass is at most 10 m_P;
  - remnants are at least 1% of rhoDM;
  - the modelling floor m0 ≥ 10^6 m_P.
  
  Then 10^6/10 = 10^5 times 1% gives about 10^3. The constant 999 is just these two arbitrary thresholds (10^6 and 1%), so it measures nothing physical. The age bound is the evaporation-time formula evaluated at that same 10^6 floor. None of the wild content is used: tunnelling into white holes, the huge interior volume, the m^4 lifetime scaling, information storage. Any "Planck-mass relics of evaporated primordial black holes are part of the dark matter" hypothesis gives the same result. That is a much older, non-wild idea (MacGibbon 1987). The hypothesis is therefore used only through its generic relic part, and the conclusion is arithmetic on chosen thresholds.
- **Novelty.** It is standard that Planck-mass relic dark matter requires evaporated primordial black holes whose initial mass exceeded the relic mass by a huge factor, with the radiated mass far larger than the relic density. Relic constraints on the primordial black-hole population and spectrum are well developed in the literature:
  - MacGibbon 1987 (Nature 329, 308)
  - Carr, Gilbert & Lidsey 1994 (astro-ph/9405027), which constrains blue spectra via relic overproduction
  - Carr et al. 2010 (arXiv:0912.5297) and the review arXiv:2002.12778
  - a 2025 LIGO-based constraint on Planck-relic formation (Trivedi & Loeb)
  
  Rovelli and Vidotto (1805.03872) also discuss the required primordial black-hole mass and evaporation era.
- **Verdict:** not worth keeping. It reduces to numbers fixed by the modelling assumptions, it doesn't depend on the white-hole part of the hypothesis, and the physics is long known.

Sources:
- [MacGibbon 1987, Nature](https://www.nature.com/articles/329308a0.pdf)
- [Carr, Gilbert & Lidsey 1994](https://pdf.arxiv.org/pdf/astro-ph/9405027)
- [Carr et al., New cosmological constraints on PBHs](https://arxiv.org/pdf/0912.5297)
- [Constraints on Primordial Black Holes](https://arxiv.org/pdf/2002.12778)
- [PBHs as Dark Matter](https://arxiv.org/pdf/1607.06077)
- [Trivedi & Loeb 2025](https://web3.arxiv.org/pdf/2509.20533)
- [Rovelli & Vidotto 2018](https://arxiv.org/abs/1805.03872)
