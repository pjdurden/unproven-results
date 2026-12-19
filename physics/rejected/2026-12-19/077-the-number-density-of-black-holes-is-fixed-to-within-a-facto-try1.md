# The number density of black holes is fixed to within a factor of a million

- Hypothesis: #77 All dark matter is asteroid-mass black holes ([file](../../hypotheses/077-all-dark-matter-is-asteroid-mass-black-holes.md), [Lean](../../formal/H077.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [077-the-number-density-of-black-holes-is-fixed-to-within-a-facto-try1.lean](077-the-number-density-of-black-holes-is-fixed-to-within-a-facto-try1.lean)

## Result
Suppose all dark matter is primordial black holes of 1e17 to 1e23 g. Define the number density of black holes n (black holes per cm³) as n = ∫ (1/M) dρ_PBH(M). Then the dark matter density alone fixes n to within six orders of magnitude:

ρ_DM / 1e23 g ≤ n ≤ ρ_DM / 1e17 g.

Example: take the local value ρ_DM ≈ 7e-25 g cm⁻³. Then n lies between about 7e-48 and 7e-42 per cm³. The typical distance between neighbouring black holes is then between about 3 AU and 350 AU. Also, n is strictly positive, so black holes must actually be present.

## How it follows from the hypothesis
1. **Nothing lies outside the window.** Split the PBH density into the part inside [1e17, 1e23] and the part outside it. The PBH total cannot exceed ρ_DM. By the hypothesis the inside part already equals ρ_DM, which is finite. So the part outside the window has measure zero (`window_full`).
2. **Almost every black hole has a mass in the window.** By step 1, almost every mass M satisfies 1e17 ≤ M ≤ 1e23, with respect to the PBH measure.
3. **Upper bound.** For almost every M, M ≥ 1e17, so 1/M ≤ 1e-17. Integrating gives n ≤ 1e-17 · ρ_PBH(all masses). The total PBH density is at most ρ_DM, so n ≤ ρ_DM / 1e17.
4. **Lower bound.** For almost every M, M ≤ 1e23, so 1/M ≥ 1e-23. Integrating gives n ≥ 1e-23 · ρ_PBH(all masses). That is at least 1e-23 · ρ_PBH([1e17, 1e23]), which by the hypothesis equals 1e-23 · ρ_DM.

## Why the hypothesis is needed
In a world with no primordial black holes, the PBH measure is zero and so n = 0. Since ρ_DM > 0, the lower bound ρ_DM / 1e23 > 0 fails. The lower bound needs all of the dark matter to sit inside the window. Without that, PBHs could carry almost none of the dark matter, or their mass could sit in heavier objects, and the count could be as small as you like.

```lean
open MeasureTheory

/-- Number density (per cm^3) of primordial black holes: each BH of mass `M`
contributes `1/M` per unit of mass density. -/
def numberDensity (w : World) : ENNReal := ∫⁻ M, ENNReal.ofReal (1 / M) ∂w.pbh

/-- The number density of black holes lies between `ρDM / 1e23` and `ρDM / 1e17`. -/
def Result (w : World) : Prop :=
  ENNReal.ofReal (w.ρDM / 10 ^ 23) ≤ numberDensity w ∧
  numberDensity w ≤ ENNReal.ofReal (w.ρDM / 10 ^ 17)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The two-sided bound ρ_DM/1e23 ≤ n ≤ ρ_DM/1e17 matches Result, and n > 0 follows from it. The English goes further in three ways:
  - It adds a worked example: a local ρ_DM ≈ 7e-25 g cm⁻³, and a spacing between black holes of about 3–350 AU. The arithmetic is right (n^(-1/3) ≈ 5e13–5e15 cm), but Result does not say it.
  - The example mixes two kinds of density. In the World model ρDM is the *cosmological* average density, and the example plugs in the *local galactic* density. Nothing in the formal statement ties the two together.
  - "Fixed to within a factor of a million" is only true because the window [1e17, 1e23] was picked to be six orders of magnitude wide.

  Since I'm unsure, I answer NO.
- **From the wild part.** This is a basic measure-theory fact: if a mass distribution of total ρ sits on [a, b], then ∫(1/M) dρ lies in [ρ/b, ρ/a]. It is just "number = mass / mass per object" with bounds on the mass per object.
  - The hypothesis is used only as "all the measure is in the interval". None of the physics is used: not Hawking evaporation (`pbh_survive`), not black holes, not dark matter. The same statement holds for any objects at all.
  - "Black holes must exist" is just a restatement of the hypothesis (PBH density = ρ_DM > 0).
  - So the result is a general fact applied to this case, not something the wild claim actually drives.
- **Novelty.** n = ρ_DM/M_PBH is how every PBH encounter-rate estimate starts. Tran, Geller, Lehmann & Kaiser (PRD 2024) use exactly this local density/mass reasoning to get a solar-system passage rate of roughly one per decade. PBS's popular treatment gives ρ_DM ≈ 7e-25 g/cm³ and the same range across the window: about one PBH in the inner solar system at any time at 1e17 g, about one per century at the top. Thoss (2024) and Loeb (2024) build on the same number densities.
- **Search:** "asteroid-mass primordial black holes dark matter number density local separation AU solar system passage" (one standard web search).
- **Verdict:** a trivial bound (number = mass ÷ mass-per-object), not worth keeping.

Sources:
- [Tran et al., arXiv 2312.17217](https://arxiv.org/html/2312.17217v3)
- [Tran et al., NSF PAR](https://par.nsf.gov/servlets/purl/10631383)
- [Tran et al., ADS](https://ui.adsabs.harvard.edu/abs/2024PhRvD.110f3533T)
- [Thoss, arXiv 2409.04518](https://arxiv.org/html/2409.04518v1)
- [PBS: How many black holes are in the solar system](https://www.pbs.org/video/how-many-black-holes-are-in-the-solar-system-0dkk6m)
- [MIT news summary](https://alumcommunity.mit.edu/news/1021268)
- [UCSC news](https://news.ucsc.edu/2024/09/primordial-black-holes/)
