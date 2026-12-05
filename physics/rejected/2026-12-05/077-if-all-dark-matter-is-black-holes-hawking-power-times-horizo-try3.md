# If all dark matter is black holes, Hawking power times horizon area cubed has a floor that does not depend on mass

- Hypothesis: #77 All dark matter is asteroid-mass black holes ([file](../../hypotheses/077-all-dark-matter-is-asteroid-mass-black-holes.md), [Lean](../../formal/H077.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [077-if-all-dark-matter-is-black-holes-hawking-power-times-horizo-try3.lean](077-if-all-dark-matter-is-black-holes-hawking-power-times-horizo-try3.lean)

## Result
Take any world. Let 𝒫 be the PBHs' total Hawking power per unit volume. Each black hole of mass M radiates c²M/(3τ(M)), where τ is the frozen lifetime law. Let 𝒜 be their total horizon area per unit volume, where each hole contributes 4πr_s². Then

 𝒫 · 𝒜³ ≥ κ · ρ_DM⁴, with κ = [c⁶ℏ / (15360 π G²)] · (16πG²/c⁴)³ ≈ 7.6·10⁻¹¹⁹ erg cm⁶ g⁻⁴ s⁻¹.

The bound holds for every mass function. Heavy holes give off little Hawking radiation but have a large total horizon area. Light holes are the reverse. However the masses are spread, the population cannot lower both quantities at once. If every hole has the same mass M, the M-dependence cancels exactly: 𝒫 = kρ/M³ and 𝒜 = aρM, so 𝒫𝒜³ = ka³ρ⁴. A population with a single mass therefore meets the floor with equality, whatever that mass is.

## How it follows from the hypothesis
1. **Support.** The hypothesis gives pbh([10¹⁷,10²³]) = ρ_DM. The axiom pbh_le_DM gives pbh(univ) ≤ ρ_DM. Since pbh(S) + pbh(Sᶜ) = pbh(univ) and pbh(S) is finite, pbh(Sᶜ) = 0 and pbh(univ) = ρ_DM. So all the dark matter is in PBHs, and almost every PBH mass lies in the window (`support_of_hyp`).
2. **Per-gram laws.** For M > 0, the Hawking power per gram is k/M³ with k = c⁶ℏ/(15360πG²). The horizon area per gram is aM with a = 16πG²/c⁴ (`hawking_eq`, `area_eq`).
3. **Finite, nonzero moments.** On the support, X = ∫k M⁻³ dμ ≤ k·10⁻⁵¹·ρ. Also ρa·10¹⁷ ≤ B = ∫aM dμ ≤ ρa·10²³. So both moments are finite real numbers and B > 0.
4. **Weighted AM-GM pointwise.** For y > 0, 1 ≤ 1/(4y³) + 3y/4, because 3y⁴ − 4y³ + 1 = (y−1)²(3y²+2y+1) ≥ 0 (`amgm_quarter`). Set y = aρM/B. Then for every mass M in the support, 1 ≤ α·(k/M³) + β·(aM), with α = B³/(4a³ρ³k) and β = 3ρ/(4B).
5. **Integrate.** Integrating against μ, whose total mass is ρ by step 1, gives ρ ≤ αX + βB = αX + 3ρ/4.
6. **Rearrange.** So ρ/4 ≤ αX. Multiplying by 4a³ρ³k gives k a³ ρ⁴ ≤ X B³, which is 𝒫·𝒜³ ≥ κρ_DM⁴ (`core`).

## Why the hypothesis is needed
The floor is proportional to the total dark-matter density, but 𝒫 and 𝒜 only count black holes. If the dark matter is not black holes, the right-hand side can be positive while the left-hand side is zero. Take the world with ρ_DM = 1 and no PBHs (`emptyWorld`). There 𝒫 = 𝒜 = 0 while κρ_DM⁴ > 0, so the Result fails.

The wild part of the claim is used in step 1, where "all of it" forces pbh(univ) = ρ_DM. That step is the only reason the dark-matter density appears on the left side of the integrated AM-GM inequality. The 10¹⁷ to 10²³ g window is used only to make the moments finite and nonzero. Once those moments exist, the constant κ does not depend on the window.

```lean
open MeasureTheory

/-- Hawking power per gram (erg g^-1 s^-1) of black holes of mass `M`:
with `τ ∝ M^3`, `dM/dt = -M/(3τ)`, so the luminosity per unit mass is `c^2/(3τ)`. -/
def hawkingPowerPerGram (M : ℝ) : ℝ := cLight ^ 2 / (3 * lifetime M)

/-- Horizon area per gram (cm^2 g^-1) of black holes of mass `M`:
one horizon of area `4π r_s^2` for every `M` grams. -/
def horizonAreaPerGram (M : ℝ) : ℝ := 4 * Real.pi * schwarzschildRadius M ^ 2 / M

/-- Total Hawking power per unit volume of the PBH population (erg cm^-3 s^-1). -/
def hawkingPower (w : World) : ENNReal :=
  ∫⁻ M, ENNReal.ofReal (hawkingPowerPerGram M) ∂w.pbh

/-- Total horizon area per unit volume of the PBH population (cm^-1). -/
def horizonArea (w : World) : ENNReal :=
  ∫⁻ M, ENNReal.ofReal (horizonAreaPerGram M) ∂w.pbh

/-- `hawkingPowerPerGram M = hawkingCoeff / M^3`. -/
def hawkingCoeff : ℝ :=
  cLight ^ 2 * (hbar * cLight ^ 4) / (3 * (5120 * Real.pi * GNewton ^ 2))

/-- `horizonAreaPerGram M = areaCoeff * M`. -/
def areaCoeff : ℝ := 16 * Real.pi * GNewton ^ 2 / cLight ^ 4

/-- Hawking power density times the cube of horizon-area density is at least
a mass-independent constant times the fourth power of the dark-matter density. -/
def Result (w : World) : Prop :=
  ENNReal.ofReal (hawkingCoeff * areaCoeff ^ 3 * w.ρDM ^ 4)
    ≤ hawkingPower w * horizonArea w ^ 3
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **Match.** The constants are correct. κ = c⁶ℏ/(15360πG²)·(16πG²/c⁴)³ ≈ 3.6·10⁴⁵ × 2.1·10⁻¹⁶⁴ ≈ 7.6·10⁻¹¹⁹, which matches hawkingCoeff·areaCoeff³. The English still claims more than the Lean does, in two places:
  - The Result section opens with "Take any world" and "The bound holds for every mass function". But the Result Lean statement is false for `emptyWorld`, so the bound holds only under the Hypothesis. That conflicts with the headline.
  - It adds that a single-mass population "meets the floor with equality, whatever that mass is". Result is only an inequality, so that statement is not part of what was proved.
- **From the wild part.** The bound is pure mathematics plus scaling. For any finite positive measure μ, Hölder's (or Jensen's) inequality gives ∫M⁻³dμ · (∫M dμ)³ ≥ μ(ℝ)⁴. That inequality is exactly steps 4–6 of the proof. The only physics in it is that τ ∝ M³ and area ∝ M², so power per gram scales as M⁻³ and area per gram as M¹. Raising the area term to the power 3 is chosen precisely so the M-dependence cancels.
  - The hypothesis does one thing: through pbh_le_DM it sets μ(ℝ) = ρ_DM, so the PBH total density can be renamed ρ_DM. That is a relabelling, not physics. Without the hypothesis the same inequality holds with ρ_PBH⁴ on the right, and it holds for any population of black holes at all.
  - The 10¹⁷–10²³ g window is used only to make the moments finite. The asteroid-mass claim, which is the actual wild part, plays no role in the bound.
  - The proof's own "Why the hypothesis is needed" section admits this: the only role is "all of it" forcing pbh(univ) = ρ_DM. So the hypothesis is used in a trivial, decorative way.
- **Physical value.** It is low. No observable is tied to 𝒫·𝒜³; total horizon area per volume is not something anyone measures, and the result says nothing about lensing or other detection. The lifetime formula is the frozen photon-only Hawking law, which is a modelling choice, not part of the hypothesis.
- **Novelty.** I searched for PBH extended mass function bounds combining Hawking luminosity, horizon area and a mass-independent or Jensen-type inequality. I found nothing that states this particular combination. The PBH literature covers extended mass functions generally: [2403.03839](https://arxiv.org/html/2403.03839v2), [1705.05567](https://arxiv.org/pdf/1705.05567), [2203.05743](https://arxiv.org/pdf/2203.05743), [2008.09683](https://www.arxiv.org/pdf/2008.09683v3), [2002.00898](https://arxiv.org/pdf/2002.00898). The underlying inequality, a moment bound from Hölder's or Jensen's inequality, is textbook. "Not found" here means nobody has bothered to write it down, not that it is a new result.
- **Verdict.** Not worth keeping. It is a standard moment inequality with the PBH density relabelled as ρ_DM, and the English overstates what was proved.
