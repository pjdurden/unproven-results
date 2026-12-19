# White-hole dark matter needs a universe older than 5120π·10^18 Planck times and Hawking radiation of at least 999 times the dark-matter density

- Hypothesis: #38 White-hole remnants are dark matter ([file](../../hypotheses/038-white-hole-remnants-are-dark-matter.md), [Lean](../../formal/H038.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [038-white-hole-dark-matter-needs-a-universe-older-than-5120-10-1-try3.lean](038-white-hole-dark-matter-needs-a-universe-older-than-5120-10-1-try3.lean)

## Result
Suppose white-hole remnants make up at least 1% of the dark matter. Then two things must hold.

1. **Age.** The universe must already be older than 5120π·10^18 Planck times. A remnant only exists after its hole has evaporated, and the lightest semiclassical hole takes that long to evaporate.
2. **Radiation budget.** Take the surviving remnants and weight each by its present number density. The mass their parent holes radiated away as Hawking radiation must be at least 999 times the observed dark-matter density. So dark matter made of white holes is the small leftover of an energy release at least about a thousand times larger.

## How it follows from the hypothesis
1. The hypothesis says ρ_rem ≥ ρ_DM/100, and ρ_DM > 0, so ρ_rem > 0.
2. A sum that is not zero has a term that is not zero. So some species i < n has all three properties: it has evaporated, its fate is a white hole, and that white hole still exists.
3. Because species i has evaporated, its evaporation time is less than t_Univ: 5120π t_P (m0/m_P)^3 < t_Univ.
4. Every primordial hole starts semiclassical, so m0/m_P ≥ 10^6 and (m0/m_P)^3 ≥ 10^18. Feeding this into step 3 gives the age bound.
5. Look at any species that counts toward ρ_rem. It has evaporated, so the hypothesis caps its remnant mass at 10 m_P. Its initial mass is at least 10^6 m_P, so m0 ≥ 10^5 · remMass. That means the mass it radiated away, m0 − remMass, is at least 99999 · remMass.
6. Multiply by each species' number density, which is never negative, and add over species. The result is radiated ≥ 99999 · ρ_rem.
7. Combine with the 1% condition: radiated ≥ 99999 · ρ_DM/100 ≥ 999 · ρ_DM.

## Why the hypothesis is needed
Without the hypothesis, nothing forces any remnants to exist, and nothing forces the evaporated species to end as tiny Planck-mass objects. Take a world whose age is one Planck time and which has no species at all. It is a valid World: every field meets its stated constraint. Its age is far below 5120π·10^18 t_P, so the Result fails there. Both parts of the Result depend on the wild content. The age bound needs remnant dark matter to actually exist. The radiation bound needs evaporated holes to end as remnants of at most 10 m_P that still survive today.

```lean
open Classical in
/-- Present-number-density-weighted mass radiated away by the parent holes of
the white-hole remnants that formed from evaporated holes and still exist today. -/
def World.radiated (w : World) : ℝ :=
  ∑ i ∈ Finset.range w.n,
    if w.evaporated i ∧ w.fate i = EndState.whiteHole ∧
        w.tUniv < w.evapTime i + w.remLife i
    then w.numDens i * (w.m0 i - w.remMass i) else 0

def Result (w : World) : Prop :=
  5120 * Real.pi * w.tP * 10 ^ 18 < w.tUniv ∧ 999 * w.rhoDM ≤ w.radiated
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: **Verdict: not worth keeping.** The Result does what the English says, but it doesn't really depend on the white-hole idea, and its content has been known for decades.

**1. MATCH (yes, with caveats).** The English gives both conjuncts correctly, the age bound and radiated ≥ 999·ρ_DM, and correctly calls `radiated` the parents' radiated mass weighted by present number density. Two problems with the wording:
- The headline phrase "Hawking radiation of at least 999 times the dark-matter density" is misleading. `radiated` is Σ n_i(m0 − remMass) at today's number density, which is mass lost at emission. It is not a present-day radiation density, because radiation redshifts relative to matter.
- The phrase "energy release about a thousand times larger" makes the same mistake.

The formal statement itself is not overstated.

**2. FROM_WILD (no).** Only two parts of the hypothesis are used:
- Remnants exist (ρ_rem ≥ ρ_DM/100 > 0), and only evaporated holes count toward ρ_rem.
- The remnant mass is at most 10 m_P.

Nothing specific to Rovelli–Vidotto is used: not the tunnelling into white holes, not the lifetime ≥ t_P(m0/m_P)^4, not the huge interior volume, not the zero cross-section. The Result holds unchanged for any stable Planck-mass relic of an evaporated primordial black hole (MacGibbon 1987). The two numbers come from the modelling side, not the physics:
- **Age bound:** the 10^6 m_P "macroscopic" cutoff the modeller chose, fed into the Hawking evaporation-time formula. In plain terms, the remnant must exist, so its parent must have evaporated, so the universe is older than the shortest evaporation time.
- **999:** just 10^6/10 × 1% ≈ 10^5 × 10^-2. Change the cutoff and the number changes with it.

So this is generic bookkeeping for primordial-black-hole relics plus a parameter choice, with the wild content only decorative.

**3. NOVELTY (known).** The relic dark-matter scenario, and the fact that relics are a tiny leftover of the parent holes' initial mass, are standard. This drives the known bound on the initial abundance β(M) ∝ κ⁻¹(M/M_Pl)^{3/2} (Carr et al.; MacGibbon). Rovelli–Vidotto's own paper also treats the remnants as the end product of small primordial holes, with almost all of their mass radiated away. Searched: "Planck mass relics primordial black hole evaporation dark matter initial abundance constraint MacGibbon Carr Gilbert Lidsey".
- [MacGibbon 1987, Nature](https://www.nature.com/articles/329308a0.pdf)
- [Carr et al., New cosmological constraints on PBHs (0912.5297)](https://arxiv.org/pdf/0912.5297)
- [Carr & Kühnel, PBHs as Dark Matter (1607.06077)](https://arxiv.org/pdf/1607.06077)
- [Constraints on PBHs (2002.12778)](https://arxiv.org/pdf/2002.12778)
- [Ultra-light PBHs / Planck-relic window (2506.16154)](https://arxiv.org/pdf/2506.16154)
- [Rovelli–Vidotto 1805.03872](https://arxiv.org/abs/1805.03872)
