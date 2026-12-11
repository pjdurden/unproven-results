# If all dark matter is asteroid-mass black holes, their number density is pinned between ρDM/1e23 and ρDM/1e17 per gram

- Hypothesis: #77 All dark matter is asteroid-mass black holes ([file](../../hypotheses/077-all-dark-matter-is-asteroid-mass-black-holes.md), [Lean](../../formal/H077.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [077-if-all-dark-matter-is-asteroid-mass-black-holes-their-number-try1.lean](077-if-all-dark-matter-is-asteroid-mass-black-holes-their-number-try1.lean)

## Result
Count the black holes rather than their mass. Each gram of dark matter held in holes of mass M (in grams) contributes 1/M black holes. So the number density of primordial black holes is n = ∫ (1/M) dρ_PBH(M), with units cm⁻³ when ρ is in g cm⁻³.

If the hypothesis holds, n is fixed within six orders of magnitude by the dark-matter density alone:

ρDM / 10²³ ≤ n ≤ ρDM / 10¹⁷.

This holds for any shape of the mass spectrum. At the local dark-matter density this means a definite number of holes per cubic astronomical unit, and that number is what sets how often one crosses the solar system or a star. Without the hypothesis there is no lower bound at all: n can be zero.

## How it follows from the hypothesis
1. The window [10¹⁷, 10²³] is part of the whole line, so ρ_PBH(window) ≤ ρ_PBH(ℝ). The World axiom `pbh_le_DM` gives ρ_PBH(ℝ) ≤ ρDM. The hypothesis sets the window's share equal to ρDM, so ρ_PBH(ℝ) = ρDM exactly. In other words, the total PBH density is finite and equals the dark-matter density.
2. The complement of the window therefore has measure ρ_PBH(ℝ) − ρ_PBH(window) = ρDM − ρDM = 0. This uses that the window is measurable and has finite measure. So almost every unit of PBH mass sits in holes with 10¹⁷ ≤ M ≤ 10²³.
3. Wherever M is in the window, 1/10²³ ≤ 1/M ≤ 1/10¹⁷.
4. Integrate these bounds almost everywhere against the PBH measure. The constant integrals are (1/10²³)·ρ_PBH(ℝ) and (1/10¹⁷)·ρ_PBH(ℝ). By step 1 these equal ρDM/10²³ and ρDM/10¹⁷.

## Why the hypothesis is needed
In `emptyWorld` there are no black holes, so n = 0. But ρDM/10²³ > 0, so the lower bound fails. Without the hypothesis the dark matter can be anything at all, and nothing forces any black holes to exist.

```lean
open MeasureTheory

/-- Number density (cm^-3) of primordial black holes: each gram of PBH density
in holes of mass `M` grams contributes `1/M` holes. -/
def numberDensity (w : World) : ENNReal :=
  ∫⁻ M, ENNReal.ofReal (1 / M) ∂ w.pbh

/-- The PBH number density is fixed, within six orders of magnitude, by the
dark-matter density alone. -/
def Result (w : World) : Prop :=
  ENNReal.ofReal (w.ρDM / (10 : ℝ) ^ 23) ≤ numberDensity w ∧
    numberDensity w ≤ ENNReal.ofReal (w.ρDM / (10 : ℝ) ^ 17)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** Result bounds a number density in cm⁻³, but the English says "per gram". The English also claims more than Result does: that the bound fixes "a definite number of holes per cubic AU" and sets "how often one crosses the solar system or a star". Neither crossing rates nor local densities are formalized. "Six orders of magnitude" and "any shape of spectrum" do match.
- **From the wild part.** No. Result is an ordinary inequality: if a finite measure of total mass ρ sits on [a, b] with a > 0, then ∫(1/M) dμ lies in [ρ/b, ρ/a]. It would hold for any mass window and anything you choose to call "dark matter". The proof never uses the physics content: Hawking evaporation (`pbh_survive`), the lifetime calculation, and the positivity axiom all go unused. The hypothesis does only two jobs. Its numbers 1e17 and 1e23 get plugged into the bounds, and the full-mass condition forces the measure to sit entirely in the window, which `pbh_le_DM` turns into total mass = ρDM. So the hypothesis is used only in an instantiated way. The argument that "without the hypothesis n can be 0" is just the empty measure, which says nothing about the hypothesis.
- **Novelty.** n_PBH = ρ_PBH/M_PBH is standard, and the literature already combines it with the 10¹⁸–10²³ g window to estimate encounter rates. Example: Tran et al., "Close encounters of the primordial kind", which projects detectable flybys about once per decade if all DM is in that window. Related work: Thoss on PBHs in the solar system, Loeb on ephemeris limits, and arXiv:2604.22961 on Oort-cloud constraints.
- **Verdict.** Not worth keeping: the result is a trivial integral bound dressed up as physics.

Sources:
- [Close encounters of the primordial kind (arXiv:2312.17217)](https://arxiv.org/html/2312.17217v3)
- [Primordial Black Holes in the Solar System (arXiv:2409.04518)](https://arxiv.org/pdf/2409.04518)
- [Excluding PBHs as DM via Solar System Ephemeris (arXiv:2408.10799)](https://arxiv.org/pdf/2408.10799)
- [Oort cloud constraints on PBH fraction (arXiv:2604.22961)](https://arxiv.org/pdf/2604.22961)
