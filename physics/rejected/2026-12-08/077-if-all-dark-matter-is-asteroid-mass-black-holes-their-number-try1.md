# If all dark matter is asteroid-mass black holes, their number density lies between ρDM/1e23 and ρDM/1e17 per cm³

- Hypothesis: #77 All dark matter is asteroid-mass black holes ([file](../../hypotheses/077-all-dark-matter-is-asteroid-mass-black-holes.md), [Lean](../../formal/H077.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [077-if-all-dark-matter-is-asteroid-mass-black-holes-their-number-try1.lean](077-if-all-dark-matter-is-asteroid-mass-black-holes-their-number-try1.lean)

## Result
Define the black-hole number density as n = ∫ (1/M) d(pbh)(M). This is the number of black holes per cm³: in each mass bin, the mass density is divided by the mass of one hole. If the hypothesis holds, then

ρDM / 10²³ g ≤ n ≤ ρDM / 10¹⁷ g.

So the dark matter would be a gas of black holes whose count per unit volume is pinned down by the dark-matter density alone. The count has a floor, so the dark matter cannot sit in a few huge objects. It also has a ceiling, so it cannot be spread into a fog of tiny ones. For example, a local density of about 7e-25 g/cm³ forces at least about 7e-48 black holes per cm³. That is roughly one per (1.1e16 cm)³, or about one per thousand cubic AU. This count sets the rate at which such holes pass through the solar system.

## How it follows from the hypothesis
1. Let I = [1e17, 1e23]. I is measurable, so pbh(I) + pbh(Iᶜ) = pbh(univ).
2. `pbh_le_DM` gives pbh(univ) ≤ ρDM. The hypothesis gives pbh(I) = ρDM, which is finite. So ρDM + pbh(Iᶜ) ≤ ρDM + 0. Cancelling ρDM leaves pbh(Iᶜ) = 0.
3. So almost every black hole has its mass in I, and the measure equals its restriction to I.
4. On I, M ≥ 1e17 > 0, so 1/1e23 ≤ 1/M ≤ 1/1e17.
5. Integrate these bounds over the restricted measure. Its total mass is pbh(I) = ρDM, so ρDM/1e23 ≤ n ≤ ρDM/1e17.

## Why the hypothesis is needed
Take the world with no black holes (`emptyWorld`, where ρDM = 1). There n = 0, but the lower bound ρDM/1e23 is positive, so the Result fails. The lower bound holds only because the hypothesis puts all the dark-matter mass into holes no heavier than 1e23 g. The upper bound holds only because the hypothesis leaves no mass outside the window. That includes light holes in the range Hawking evaporation would still allow.

```lean
open MeasureTheory

/-- Number density of primordial black holes (per cm^3): mass density in each
mass bin divided by the mass of one hole. -/
def numberDensity (w : World) : ENNReal :=
  ∫⁻ M, ENNReal.ofReal (1 / M) ∂w.pbh

def Result (w : World) : Prop :=
  ENNReal.ofReal (w.ρDM / (10 : ℝ) ^ 23) ≤ numberDensity w ∧
    numberDensity w ≤ ENNReal.ofReal (w.ρDM / (10 : ℝ) ^ 17)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH fails because the English adds claims the Result doesn't make, and its worked example is wrong.**
  - The Result is only the two-sided bound ρDM/1e23 ≤ ∫(1/M) d(pbh) ≤ ρDM/1e17. The English also says this count "sets the rate at which such holes pass through the solar system." The formal statement has nothing about that.
  - The example plugs in a *local* density (7e-25 g/cm³). In the model, ρDM is the *cosmological* density.
  - The arithmetic is wrong. A density of 7e-48 per cm³ means one hole per 1.4e47 cm³. That is a cube about 5.2e15 cm on a side, not 1.1e16 cm. It is also about 4e7 AU³, not "a thousand cubic AU" (1 AU³ ≈ 3.35e39 cm³).
  - The wording is backwards too: "at least 7e-48 per cm³" means *at most* one hole per 1.4e47 cm³. The text reads as if it were a typical spacing.
- **FROM_WILD fails because the Result is a trivial fact about measures.**
  - Any measure whose total mass m sits on [a, b] with a > 0 gives m/b ≤ ∫(1/M) ≤ m/a. The hypothesis is used only to say the measure lives on the window and has total mass ρDM. Then the bound is just n = ρ/M bracketed by the endpoints.
  - None of the physics is used: not the Hawking lifetime, not the survival axiom, not lensing, not star capture. The lower window edge (1e17 g, set by evaporation) and the upper edge (1e23 g, set by microlensing) appear only as numbers fed in, not as physical constraints.
  - This is a restatement plus a textbook bound, not a consequence that rests on the wild part of the hypothesis.
- **NOVELTY: it's known.** n = ρDM/M_PBH is the standard input to every PBH encounter-rate calculation. For example, Tran, Geller, Lehmann & Kaiser (PRD 110, 063533) use a monochromatic mass function with n = ρ/M to estimate solar-system flyby rates for 1e18–1e23 g PBHs, getting about one detectable flyby per decade.
- **Verdict:** not worth keeping.

Searched: "primordial black hole dark matter number density n = ρDM / M asteroid mass 1e17 1e23 g solar system encounter rate".

Sources:
- [arXiv:2312.17217, Close encounters of the primordial kind](https://arxiv.org/abs/2312.17217)
- [ADS: PRD 110, 063533](https://ui.adsabs.harvard.edu/abs/2024PhRvD.110f3533T)
- [arXiv:2409.04518, PBHs in the Solar System](https://arxiv.org/html/2409.04518v1)
- [arXiv:0802.3119, PBHs and asteroid danger](https://arxiv.org/pdf/0802.3119)
- [UCSC news](https://news.ucsc.edu/2024/09/primordial-black-holes/)
