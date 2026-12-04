# Remnant dark matter requires a minimum number density of already-evaporated primordial holes

- Hypothesis: #38 White-hole remnants are dark matter ([file](../../hypotheses/038-white-hole-remnants-are-dark-matter.md), [Lean](../../formal/H038.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [038-remnant-dark-matter-requires-a-minimum-number-density-of-alr-try1.lean](038-remnant-dark-matter-requires-a-minimum-number-density-of-alr-try1.lean)

## Result

In any world where the hypothesis holds, the present number density of primordial black holes that have already finished evaporating is at least

  ρ_DM / (1000 m_P).

So the observed dark-matter density does more than allow a population of evaporated holes. It sets a lower bound on how many of them there must be per unit volume. The bound depends on the dark-matter density and the Planck mass. It does not depend on the holes' initial masses. A large share of the dark matter has to sit in a huge number of tiny objects, because each remnant is at most 10 Planck masses. One consequence is that at least one species must already have evaporated by today.

## How it follows from the hypothesis

1. Fix a species i < n. Its term in ρ_rem is nonzero only when it has evaporated, ended as a white hole and still exists. In that case the hypothesis bounds the remnant mass by remMass i ≤ 10 m_P. Number densities are nonnegative, so numDens i · remMass i ≤ 10 m_P · numDens i.
2. If the remnant condition fails, the term is 0. That is at most 10 m_P times the species' count in the evaporated sum, whether or not the species evaporated. This uses numDens ≥ 0 and m_P > 0.
3. Add up over all species: ρ_rem ≤ 10 m_P · N_evap. Here N_evap = Σ_{i<n, evaporated} numDens i.
4. The hypothesis says remnants are at least 1% of the dark matter: ρ_DM/100 ≤ ρ_rem. Combining this with step 3 gives ρ_DM ≤ 1000 m_P · N_evap. Divide by 1000 m_P > 0.

## Why the hypothesis is needed

Without the hypothesis, evaporated holes do not have to account for any dark matter. Take a world with no primordial black-hole species at all (n = 0). Then N_evap = 0, but ρ_DM / (1000 m_P) = 1/1000 > 0, so the Result fails. The bound only holds because the claim ties a fixed share of the observed dark matter to Planck-mass relics of evaporated holes.

```lean
open Classical in
/-- Present number density of primordial black holes (summed over species)
that have already finished Hawking evaporating. -/
def evapNumDens (w : World) : ℝ :=
  ∑ i ∈ Finset.range w.n, if w.evaporated i then w.numDens i else 0

/-- The number density of already-evaporated primordial holes is at least
ρ_DM / (1000 m_P). -/
def Result (w : World) : Prop :=
  w.rhoDM / (1000 * w.mP) ≤ evapNumDens w
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The core inequality ρ_DM/(1000 m_P) ≤ N_evap is stated correctly. Two smaller claims also hold. The bound doesn't depend on m0, and at least one species has evaporated, which follows because ρ_DM > 0. But the English says "A large share of the dark matter has to sit in a huge number of tiny objects." The hypothesis only requires a 1% share, so "large share" overclaims. "Huge number" doesn't appear in Result at all. Result is one bare inequality. Since I'm unsure, this counts as NO.
- **FROM_WILD.** This is just number density = mass density / mass per object, so n ≥ ρ/m_max. Both constants in it were added during formalization and are not part of Rovelli–Vidotto. The 1% floor on ρ_rem/ρ_DM is a modelling choice. The 10 m_P ceiling on remnant mass is a chosen number for "Planck-scale". 1000 = 100 × 10 is simply the product of these two. The physically wild parts play no role in the proof. Those are black-to-white-hole tunnelling, lifetime ∝ m⁴, huge interior volume, and zero cross-section. The only things the proof uses are two numerical bounds and nonnegativity. Any dark matter made of objects with mass at most M and a share of at least f gives n ≥ fρ/M in exactly the same way. Calling this a consequence of "white holes are dark matter" is unearned. Swap in "relics weigh at most 10 m_P and make up at least 1% of DM" and it's the same result.
- **NOVELTY.** The order-of-magnitude statement n ~ ρ_DM/m_P is in the source literature already. Rovelli–Vidotto put it at about one Planck-mass white hole per 10⁴ km³ for the local DM density. Barrau also studies the remnant density and its constraints.
- **Verdict.** Not worth keeping. It's a trivial mass-to-number conversion of constants that were themselves chosen during formalization, and the literature already states it.
- **Search:** "Rovelli Vidotto white hole remnants dark matter number density Planck mass remnant per cubic kilometers"
  - https://arxiv.org/abs/1804.04147 (Bianchi, Christodoulou, D'Ambrosio, Haggard, Rovelli, "White-hole dark matter and the origin of past low-entropy": about one remnant per 10,000 km³)
  - https://arxiv.org/abs/1805.03872v2 (Rovelli and Vidotto, the source)
  - https://ar5iv.labs.arxiv.org/html/2101.01949 (Barrau, "Closer look at white hole remnants": constraints on remnant density)
  - https://arxiv.org/pdf/gr-qc/0205106 (Black Hole Remnants and Dark Matter)
