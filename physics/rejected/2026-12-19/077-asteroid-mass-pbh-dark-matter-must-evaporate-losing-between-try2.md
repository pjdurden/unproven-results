# Asteroid-mass PBH dark matter must evaporate, losing between 1e-27 and 1e-8 of itself per age of the universe

- Hypothesis: #77 All dark matter is asteroid-mass black holes ([file](../../hypotheses/077-all-dark-matter-is-asteroid-mass-black-holes.md), [Lean](../../formal/H077.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [077-asteroid-mass-pbh-dark-matter-must-evaporate-losing-between-try2.lean](077-asteroid-mass-pbh-dark-matter-must-evaporate-losing-between-try2.lean)

## Result
Define the Hawking loss of a world as the dark-matter mass density that its black holes radiate away over one present age of the universe, at their current evaporation rate. A black hole of mass M with lifetime τ(M) ∝ M³ loses mass at the rate M/(3τ(M)), and there are dρ/M such holes per mass bin, so the loss is ∫ t_U/(3τ(M)) dρ_PBH(M).

Result: the loss is at least ρ_DM/10^27 and at most ρ_DM/10^8. So if the hypothesis holds, dark matter cannot be absolutely stable. It must be turning into radiation at a nonzero rate. That rate is still far too small to matter: less than one part in 10^8 of the dark matter has evaporated over one age of the universe.

## How it follows from the hypothesis
1. Write the lifetime as τ(M) = π·K·M³ with K = 5120 G²/(ħc⁴) > 0. This shows τ increases with mass, and 3KM³ ≤ τ(M) ≤ 4KM³ because 3 < π ≤ 4.
2. Two numerical facts from G, c, ħ and t_U: 10^8·t_U ≤ 9K·(10^17)³, and 12K·(10^23)³ ≤ 10^27·t_U.
3. For every mass M in [10^17, 10^23] g, steps 1 and 2 give 10^-27 ≤ t_U/(3τ(M)) ≤ 10^-8.
4. From the hypothesis and `pbh_le_DM`, the total PBH density equals ρ_DM. The interval already holds all of it, so the complement of [10^17, 10^23] has PBH measure zero. That means almost every black hole lies in the window.
5. Integrate the pointwise bounds from step 3 over the PBH measure, using step 4 so the bounds hold almost everywhere. Integrating a constant gives that constant times the total PBH density ρ_DM, which yields both inequalities.

## Why the hypothesis is needed
In a world with no primordial black holes (`emptyWorld`), nothing evaporates. The Hawking loss is 0, which is below ρ_DM/10^27, so the lower bound fails. The claim that dark matter must be decaying comes entirely from the hypothesis that the dark matter is black holes in this mass window.

```lean
open MeasureTheory

/-- Dark-matter mass density (g cm^-3) radiated by Hawking evaporation over one
present age of the universe, at the present rate: a hole of mass `M` loses mass at
rate `M / (3 * lifetime M)`, and there are `dρ / M` such holes. -/
def hawkingLoss (w : World) : ENNReal :=
  ∫⁻ M, ENNReal.ofReal (tUniverse / (3 * lifetime M)) ∂w.pbh

/-- Dark matter evaporates: per age of the universe it loses at least a fraction
1e-27 of its density and at most a fraction 1e-8. -/
def Result (w : World) : Prop :=
  ENNReal.ofReal (w.ρDM / 10 ^ 27) ≤ hawkingLoss w ∧
  hawkingLoss w ≤ ENNReal.ofReal (w.ρDM / 10 ^ 8)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**Match.** The bounds in the English summary are the same as Result's. Two things in the English go beyond what Result says:
- **Cumulative vs. rate.** Result is a bound on the *present* evaporation rate multiplied by t_U. The English says "less than one part in 10^8 of the dark matter **has evaporated** over one age of the universe", which is a claim about the total history. Result doesn't say that.
- **Stability.** "Dark matter cannot be absolutely stable" assumes the model's own premise that Hawking evaporation happens. That premise is built into the World/lifetime model, not proved by Result.

**From the wild part.** No. Result is plug-in arithmetic: put the Hawking lifetime τ(M) = 5120πG²M³/(ħc⁴) into t_U/(3τ) at the two ends of the window, then integrate a constant against a measure. The bounds come from known physics (the modelling choice of semiclassical Hawking evaporation) and the numbers 10^17 and 10^23. The hypothesis is only used to put all the measure inside the window. Any "dark matter in mass window X" assumption would give the same kind of statement.

The counterexample also proves nothing interesting. `emptyWorld` fails only because it has no black holes, so the result just says "black holes Hawking-radiate." The "wild" content of the hypothesis is that PBHs make up *all* of the dark matter and they are what's missing. Result doesn't use that.

There are also physics problems:
- The lifetime formula leaves out the greybody/degrees-of-freedom factor F(M), which BlackHawk-based analyses use. This shifts the constants by factors of order 1 to 10.
- The 10^-27 lower bound is loose by about 9 orders of magnitude. The actual spread across the window is (10^6)^3 = 10^18.

**Novelty.** This is textbook material. It is well known that black holes heavier than about 5×10^14 g outlive the universe. It is also known that the lower edge of the window, about 10^17 g, is set exactly by Hawking-radiation constraints, so any fractional loss in this window is tiny. The memory-burden literature looks at this same evaporation in detail.

Search: "primordial black hole 1e17 g Hawking evaporation lifetime mass loss fraction asteroid-mass dark matter".

Sources:
- [arXiv:2503.21005](https://arxiv.org/abs/2503.21005) (Can a Breakdown of Hawking Evaporation Open a New Mass Window…)
- [arXiv:2404.16815](https://arxiv.org/html/2404.16815v2) (lifetime ≈ M³/(3F(M)), BlackHawk)
- [arXiv:2006.03608](https://arxiv.org/pdf/2006.03608) (BBN constraints)
- [arXiv:2402.17823](https://arxiv.org/abs/2402.17823v1)
- [arXiv:2006.02838](https://arxiv.org/abs/2006.02838)

Verdict: discard.
