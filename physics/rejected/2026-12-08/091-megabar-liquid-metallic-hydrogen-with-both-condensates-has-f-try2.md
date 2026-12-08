# Megabar liquid metallic hydrogen with both condensates has fractional-flux vortices and a neutral mode that magnetic screening cannot remove

- Hypothesis: #91 Metallic hydrogen is a superconducting superfluid ([file](../../hypotheses/091-metallic-hydrogen-is-a-superconducting-superfluid.md), [Lean](../../formal/H091.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [091-megabar-liquid-metallic-hydrogen-with-both-condensates-has-f-try2.lean](091-megabar-liquid-metallic-hydrogen-with-both-condensates-has-f-try2.lean)

## Result
Take any model in which the hypothesis holds. Then there is a state with P ≥ 10¹¹ Pa and T > 0 where the hydrogen is a metallic liquid and the following holds. Write the phase stiffnesses of the electron and proton condensates as a = ρe/me and b = ρp/mp, where ρ = -α/β is the equilibrium density. Use units e = ħ = 1, with circulation and flux counted in quanta. The gauge-coupled gradient energy is

E(ge, gp, A) = a(ge + A)² + b(gp − A)²

The electron has charge −1 and the proton has charge +1. For this energy:

1. Both stiffnesses are strictly positive.
2. For every pair of phase gradients there is one best screening field, A* = (b·gp − a·ge)/(a+b). It minimises E over all A.
3. Even after optimal screening, an energy remains: E(A*) = K(ge+gp)², where K = ab/(a+b). K is strictly positive and strictly smaller than both a and b. The field couples to every combination of the two phases except the sum θe+θp, so this neutral superfluid mode cannot be screened.
4. A vortex that winds only the electron phase carries a fraction a/(a+b) of the flux quantum. A vortex that winds only the proton phase carries b/(a+b). Both fractions lie strictly between 0 and 1, and they add up to exactly one flux quantum.

## How it follows from the hypothesis
1. **Condensed means α < 0.** If α ≥ 0 and β > 0, then f(σ) = ασ + (β/2)σ² ≥ 0 = f(0) for every σ ≥ 0. So the uncondensed state would be the minimum, and the species would not be condensed. Since both species are condensed, αe < 0 and αp < 0 at the chosen (P, T). (`alpha_neg`)
2. **Both stiffnesses are positive.** ρ = −α/β > 0. Dividing by me > 0, and by mp > me > 0, gives a > 0 and b > 0. (`stiff_pos`)
3. **Completing the square in A.** For any ge, gp, A: E = K(ge+gp)² + (a+b)(A − A*)². (`key`, using field_simp and ring)
4. **Optimal screening.** From step 3, A* minimises E because (a+b)(A−A*)² ≥ 0. The minimum value is K(ge+gp)².
5. **The neutral stiffness sits between 0 and min(a, b).** We have K = a·(b/(a+b)) with 0 < b/(a+b) < 1, so 0 < K < a. The same argument gives K < b.
6. **Fractional fluxes.** −A*(1,0) = a/(a+b) and A*(0,1) = b/(a+b). Each lies in (0,1) because a, b > 0. Their difference A*(0,1) − A*(1,0) is (a+b)/(a+b) = 1.

## Why the hypothesis is needed
Everything above depends on both stiffnesses being strictly positive at a megabar liquid-metal state. Only the hypothesis provides that. Suppose the protons are not liquid, or one species does not condense, so that b ≤ 0. Then there is no fractional splitting of the flux quantum and no neutral mode that survives screening. `needs` uses a world where hydrogen is never liquid, and there Result fails. `reverse` shows the converse: positive stiffnesses force α < 0, which means both species are condensed. So, given the liquid, metal, pressure and temperature conditions, Result is equivalent to the hypothesis.

```lean
/-- Equilibrium superfluid density `ρ = -α/β` of a GL condensate. -/
def condDensity (α β : ℝ) : ℝ := -α / β

/-- Phase stiffness `ρ / m` of a condensate of particles of mass `m`. -/
def phaseStiff (α β m : ℝ) : ℝ := condDensity α β / m

/-- Gauge-coupled gradient energy density (units e = ħ = 1) for phase gradients
    `ge`, `gp` and vector potential `A`; electron charge −1, proton charge +1. -/
def gradE (a b ge gp A : ℝ) : ℝ := a * (ge + A) ^ 2 + b * (gp - A) ^ 2

/-- The screening vector potential selected by the charged mode. -/
def screen (a b ge gp : ℝ) : ℝ := (b * gp - a * ge) / (a + b)

/-- Stiffness of the neutral (θe + θp) superfluid mode. -/
def neutralStiff (a b : ℝ) : ℝ := a * b / (a + b)

/-- Vortex and screening physics of a two-component charged condensate with
    stiffnesses `a` (electrons) and `b` (protons). -/
def VortexPhysics (a b : ℝ) : Prop :=
  0 < a ∧ 0 < b ∧
  (∀ ge gp A : ℝ, gradE a b ge gp (screen a b ge gp) ≤ gradE a b ge gp A) ∧
  (∀ ge gp : ℝ, gradE a b ge gp (screen a b ge gp) = neutralStiff a b * (ge + gp) ^ 2) ∧
  0 < neutralStiff a b ∧ neutralStiff a b < a ∧ neutralStiff a b < b ∧
  0 < -screen a b 1 0 ∧ -screen a b 1 0 < 1 ∧
  0 < screen a b 0 1 ∧ screen a b 0 1 < 1 ∧
  screen a b 0 1 - screen a b 1 0 = 1

def Result (w : World) : Prop :=
  ∃ P T : ℝ, 1e11 ≤ P ∧ 0 < T ∧ w.isLiquid P T ∧ w.isMetal P T ∧
    VortexPhysics (phaseStiff (w.αe P T) (w.βe P T) w.me)
                  (phaseStiff (w.αp P T) (w.βp P T) w.mp)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** Items 1–4 of the English do match `VortexPhysics`. The sign convention also checks out: −A*(1,0) = a/(a+b), A*(0,1) = b/(a+b), and their sum is 1. But the English claims more than Result says, so I answered NO:
  - It says Result "is equivalent to the hypothesis given the liquid, metal, pressure and temperature conditions". Result has no converse. That claim rests on separate `reverse` and `needs` theorems I was not shown.
  - Item 3 says the field "couples to every combination of the two phases except the sum θe+θp". Result only proves the 1-D algebraic identity E(A*) = K(ge+gp)² for scalar gradients. That says nothing about vortex energetics, the logarithmic divergence of single fractional vortices, or the topology.
  - The headline says the hydrogen "has fractional-flux vortices". Result only gives the coefficients −A*(1,0) and A*(0,1). It never proves that a vortex solution exists.
  - Physics caveat: as written, `gradE` uses a = ρe/me with ħ = e = 1, which drops factors (in the standard form the stiffness goes as ρ/m). This does not affect the fractions.
- **FROM_WILD.** All the content of Result comes from completing the square in A: a(ge+A)² + b(gp−A)² = K(ge+gp)² + (a+b)(A−A*)². That holds for any a, b > 0. The hypothesis is used only to get αe, αp < 0 and hence positive stiffnesses. The liquid, metal, megabar and T > 0 conditions are copied through untouched, and the assumption mp > me only supplies mp > 0. Nothing about metallic hydrogen, the wild part, enters. The result is generic algebra for any two-component, oppositely charged GL model with one shared gauge field. It is a textbook consequence of the modelling assumptions.
- **NOVELTY.** This is exactly Babaev's 2002 result: in a two-component charged condensate, a vortex winding one phase carries flux in proportion to that component's stiffness, and the neutral mode cannot be screened. The 2004 Babaev–Sudbø–Ashcroft paper the hypothesis is taken from applies it directly to liquid metallic hydrogen, including the neutral counterflow mode. Silaev (2010) estimates the flux of protonic fractional vortices in liquid metallic hydrogen. The Babaev–Jäykkä–Speight paper (arXiv 0903.3339) extends the analysis.
- Search run: "Babaev fractional flux vortices two-component liquid metallic hydrogen neutral mode superconductor superfluid".
- **Verdict:** not worth keeping. This is a restatement of known two-component GL algebra, with the hypothesis used only to make the stiffnesses positive.

Sources:
- [Babaev 2002, fractional-flux vortices in two-gap superconductors, cond-mat/0201488](https://arxiv.org/pdf/cond-mat/0201488)
- [Babaev, Sudbø, Ashcroft 2004, cond-mat/0410408](https://pdf.arxiv.org/pdf/cond-mat/0410408)
- [Babaev et al. 2004, composite vortices in two-component superconductors, cond-mat/0411031](https://web3.arxiv.org/pdf/cond-mat/0411031)
- [Babaev, Jäykkä, Speight 2009, arXiv:0903.3339](https://arxiv.org/pdf/0903.3339)
- [Silaev 2010, arXiv:1008.1194](https://arxiv.org/pdf/1008.1194)
- [arXiv:1403.3373 (multicomponent GL, fractional-vortex bound states)](https://www.arxiv.org/pdf/1403.3373)
