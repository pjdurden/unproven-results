# White-hole dark matter implies at least 10^21 Planck volumes of hidden interior per Planck mass of dark matter

- Hypothesis: #38 White-hole remnants are dark matter ([file](../../hypotheses/038-white-hole-remnants-are-dark-matter.md), [Lean](../../formal/H038.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [038-white-hole-dark-matter-implies-at-least-10-21-planck-volumes-try1.lean](038-white-hole-dark-matter-implies-at-least-10-21-planck-volumes-try1.lean)

## Result
Define the hidden interior volume density of a world. This is the sum, over every species that has finished evaporating, of its number density times the interior volume of its end-state object. Under the hypothesis, this density is bounded below by the observed dark-matter density:

  (hidden interior volume per unit ordinary volume) ≥ 10^21 l_P^3 · ρ_DM / m_P.

So for every Planck mass of dark matter, at least 10^21 Planck volumes of interior space sit inside remnants. That much hidden volume exists even though the remnants carry almost no mass.

## How it follows from the hypothesis
1. Take a species i < n that has evaporated. The hypothesis gives remMass i ≤ 10 m_P and remVol i ≥ (m0 i / m_P)^4 l_P^3.
2. The modelling assumption 10^6 m_P ≤ m0 i gives m0 i / m_P ≥ 10^6. Raising to the fourth power gives remVol i ≥ 10^24 l_P^3.
3. The term this species contributes to ρ_rem is either numDens·remMass or 0, so it is at most numDens i · 10 m_P. Multiply by 10^23 l_P^3. The result is at most m_P · numDens i · 10^24 l_P^3, which is at most m_P · numDens i · remVol i.
4. A species that has not evaporated adds 0 to both sums.
5. Adding the terms over all species gives 10^23 l_P^3 ρ_rem ≤ m_P · (hidden volume density).
6. The hypothesis gives ρ_DM / 100 ≤ ρ_rem. Combining this with step 5 gives 10^21 l_P^3 ρ_DM ≤ m_P · (hidden volume density).

## Why the hypothesis is needed
In `wNo` the evaporated holes leave nothing behind, so every remVol is 0 and the hidden volume density is 0. Because ρ_DM = 1 > 0, the bound 10^21 ≤ 0 fails. Standard physics (Hawking evaporation plus a dark-matter density) puts no constraint on interior volume. The bound comes only from tying the dark matter to Planck-mass remnants with interiors that scale like m^4.

```lean
open Classical in
/-- Total interior volume, per unit ordinary volume, of the end-state objects
of all species that have finished evaporating. -/
def World.remVolDensity (w : World) : ℝ :=
  ∑ i ∈ Finset.range w.n,
    if w.evaporated i then w.numDens i * w.remVol i else 0

/-- Hidden interior volume density is at least 10^21 Planck volumes per
Planck mass of observed dark-matter density. -/
def Result (w : World) : Prop :=
  10 ^ 21 * w.lP ^ 3 * w.rhoDM ≤ w.mP * w.remVolDensity
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOTES: Not worth keeping.

1. **Match.** The English claim is the Lean `Result`: 10^21 l_P^3 ρ_DM ≤ m_P · (the sum, over evaporated species, of numDens · remVol). The extra phrase "even though the remnants carry almost no mass" is commentary, not part of the claim. One small point: `remVolDensity` counts every evaporated species whether or not its remnant still exists, and the English says this. Under the hypothesis this makes no difference.

2. **The result is just arithmetic on clauses the hypothesis states outright. It is not a consequence of the wild idea.** The hypothesis sets three bounds by hand:
   - remnant mass ≤ 10 m_P
   - interior volume ≥ (m0/m_P)^4 l_P^3
   - remnants make up at least 1% of the dark matter

   The modelling assumption m0 ≥ 10^6 m_P gives a volume of at least 10^24 l_P^3 per remnant. Dividing by the 10 m_P mass cap and the 1/100 fraction gives 10^24 / 10 / 100 = 10^21. Every number comes from either a stipulated clause or the arbitrary 10^6 floor. None comes from the tunnelling physics. The 10^21 tracks those chosen constants: change the 10^6 floor, the 10 m_P cap or the 1% to anything else and the "result" changes with them. So the hypothesis is used only by instantiating its inequalities, and the result is a restatement of "Planck-mass objects with huge volume" in volume-per-mass units.

   The `wNo` counterexample shows only that the result needs some remnant with volume. It does not show that the white-hole mechanism matters. The physics is also shaky: the "interior volume ∝ m^4" clause is not standard. The Christodoulou–De Lorenzo volume growth gives V ∼ M^5 at the end of evaporation (the bound would then be stronger, but it still sits in the input). The m^4 scaling in Rovelli–Vidotto is for the remnant's lifetime, not its volume.

3. **Novelty.** That Planck-mass remnants have huge interiors (large volume per unit mass) is the central premise of Rovelli–Vidotto and the papers it builds on. The bound adds only a constant fixed by the chosen inputs. Treat it as known. Sources:
   - The original white-hole dark matter paper also estimates remnant number density from dark-matter density: [arXiv:1804.04147](https://arxiv.org/pdf/1804.04147v2).
   - The stability argument that the hypothesis cites: [arXiv:1805.03872](https://arxiv.org/abs/1805.03872v2).
   - The 2025 paper that uses V ∼ M^5 to revise the remnant lifetime to M^5: [arXiv:2504.05492](https://arxiv.org/pdf/2504.05492).
   - Later work finding that inflation tightly limits remnant density: [arXiv:2101.01949](https://ar5iv.labs.arxiv.org/html/2101.01949).

   I ran one search. It did not find this exact volume-per-dark-matter-mass inequality stated anywhere, but it is trivially implied by these papers.
