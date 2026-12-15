# Rotating metallic hydrogen acquires windings at rates set only by the mass of one electron plus one proton

- Hypothesis: #91 Metallic hydrogen is a superconducting superfluid ([file](../../hypotheses/091-metallic-hydrogen-is-a-superconducting-superfluid.md), [Lean](../../formal/H091.lean))
- Date: 2026-12-15
- Status: REJECTED
- Lean: [091-rotating-metallic-hydrogen-acquires-windings-at-rates-set-on-try1.lean](091-rotating-metallic-hydrogen-acquires-windings-at-rates-set-on-try1.lean)

## Result

Take a ring of radius R, rotating at angular velocity Ω, filled with dense hydrogen. The electron-pair condensate winds Ne times around the ring and the proton-pair condensate winds Np times. The magnetic flux through the ring is free to take whatever value lowers the energy.

**Claim.** There is a metallic liquid state at P ≥ 1 Mbar and T > 0, with equilibrium pair densities ρe and ρp, such that for every Ω and all integers Ne, Np:

(Ne, Np) is a ground state of the rotating ring if and only if |Ne + Np − 2(me + mp)Ω| ≤ 1/2, in units ħ = R = 1.

Consequences:

- **Evenly spaced steps.** The total winding Ne + Np climbs a staircase as the ring spins up. The first winding enters at Ω = ħ/(4(me + mp)R²), and later ones follow at intervals of ħ/(2(me + mp)R²). For R = 10 micrometres the interval is about 315 rad/s.
- **Universal positions.** The steps do not depend on the condensate densities, the Ginzburg-Landau coefficients, pressure or temperature.
- **The mass that appears is that of two electrons plus two protons**, the content of an H2 molecule, although the fluid contains no molecules. Neither the electron-pair mass nor the proton-pair mass appears alone.
- **An ordinary superconductor has no such staircase.** With one condensate, the flux adjusts to cancel the effect of rotation completely, and the state without winding stays optimal at every Ω.

Model used: each condensate has uniform density equal to its bulk equilibrium value. The kinetic energy in the rotating frame is the sum of (pair density) × (pair mass) × (relative velocity)²/2. The pair charges are −2e and +2e, and φ is the flux in units of h/2e. The magnetic field energy and any direct drag between the condensates are neglected. The unusual rotational response of such two-component systems is a known theme in the literature. The result here is a self-contained theorem for the ring model.

## How it follows from the hypothesis

1. **Equilibrium densities exist** (`exists_eq`). Since β > 0, the free energy αρ + βρ²/2 has a minimiser on ρ ≥ 0.
2. **Condensed means positive density** (`condensed_iff`). At a minimiser ρ, the species is condensed exactly when ρ > 0. If both 0 and some ρ > 0 were minimisers, ρ/2 would have lower energy. The hypothesis therefore gives ρe > 0 and ρp > 0 in the same state.
3. **Relaxing the flux** (`relax`). Write the energy as a(x + φ)² + b(y − φ)², with a = ρe/(4me), b = ρp/(4mp), x = Ne − 2meΩ and y = Np − 2mpΩ. The charges are opposite, so φ enters with opposite signs. Completing the square gives the minimum K(x + y)², with K = ab/(a + b).
4. **Flux drops out of the sum.** Here x + y = Ne + Np − 2(me + mp)Ω. The densities survive only in K, which is strictly positive because both condensates are present.
5. **Integer minimisation** (`nearest`). An integer n minimises (n − s)² over all integers if and only if |n − s| ≤ 1/2.
6. **Combination** (`ring_law`). Since K > 0, it cancels from every energy comparison, which gives the stated law.

## Why the hypothesis is needed

If either density is zero, then K = 0. One flux value brings the remaining condensate to zero energy at every Ω (`no_threshold`), so the state (0, 0) is always a ground state and the law fails at 2(me + mp)Ω = 1.

The counterexample in `needs` is a metallic liquid at every pressure and temperature with condensed electrons and normal protons, which is an ordinary liquid superconductor. The failure therefore comes from the missing proton condensate, not from a missing liquid or metal.

The converse also holds (`reverse`): observing this staircase in a megabar metallic liquid implies that both species are condensed.

```lean
/-- `ρ` is an equilibrium density: it minimises the GL free energy on `ρ ≥ 0`. -/
def IsEqDensity (α β ρ : ℝ) : Prop :=
  0 ≤ ρ ∧ ∀ σ : ℝ, 0 ≤ σ → glFree α β ρ ≤ glFree α β σ

/-- Kinetic energy, in the frame rotating at angular velocity `Ω`, of a ring of unit
    radius (with hbar = 1). Electron pairs (mass `2 me`, charge -2e, density `ρe`) wind
    `Ne` times, proton pairs (mass `2 mp`, charge +2e, density `ρp`) wind `Np` times,
    and `φ` is the enclosed magnetic flux in units of h/2e. -/
def ringEnergy (w : World) (ρe ρp Ω : ℝ) (Ne Np : ℤ) (φ : ℝ) : ℝ :=
  ρe / (4 * w.me) * (((Ne : ℝ) - 2 * w.me * Ω) + φ) ^ 2 +
    ρp / (4 * w.mp) * (((Np : ℝ) - 2 * w.mp * Ω) - φ) ^ 2

/-- The windings `(Ne, Np)` are a ground state of the rotating ring: with a suitable
    flux, their energy is at most that of any other windings with any flux. -/
def RingGround (w : World) (ρe ρp Ω : ℝ) (Ne Np : ℤ) : Prop :=
  ∃ φ : ℝ, ∀ (M N : ℤ) (χ : ℝ),
    ringEnergy w ρe ρp Ω Ne Np φ ≤ ringEnergy w ρe ρp Ω M N χ

/-- Some megabar metallic liquid state has equilibrium densities for which the ground
    state windings of a rotating ring are exactly those whose sum is within 1/2 of
    `2 (me + mp) Ω`, whatever the densities are. -/
def Result (w : World) : Prop :=
  ∃ P T ρe ρp : ℝ, 1e11 ≤ P ∧ 0 < T ∧ w.isLiquid P T ∧ w.isMetal P T ∧
    IsEqDensity (w.αe P T) (w.βe P T) ρe ∧
    IsEqDensity (w.αp P T) (w.βp P T) ρp ∧
    ∀ (Ω : ℝ) (Ne Np : ℤ),
      RingGround w ρe ρp Ω Ne Np ↔
        |((Ne + Np : ℤ) : ℝ) - 2 * (w.me + w.mp) * Ω| ≤ 1 / 2
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN

NOTES:

**MATCH**
- The central "Claim" paragraph is a fair reading of `Result`: there is some state with P ≥ 1 Mbar and T > 0, and the iff holds for all Ω, Ne and Np. The arithmetic also checks: the interval ħ/(2(me+mp)R²) at R = 10 µm is about 315 rad/s.
- The write-up as a whole claims more than `Result` says:
  - **Universality.** "Universal positions" (no dependence on densities, GL coefficients, P or T) is stated as a consequence. `Result` is existential: it gives one (P, T, ρe, ρp). The formula contains no densities, but `Result` does not say it holds for every co-condensed state. The docstring phrase "whatever the densities are" is likewise not what the quantifiers say.
  - **Ordinary superconductors.** "An ordinary superconductor has no such staircase" is not in `Result`. It is attributed to separate lemmas (`no_threshold`, `needs`).
  - **Converse.** "Observing this staircase implies both species are condensed" is also not in `Result`. It is attributed to `reverse`.
  - **Title.** It speaks of rotating metallic hydrogen in general. The theorem covers an idealised ring with uniform density, freely relaxing flux, and no field energy or drag. The body discloses most of this, but the title does not.
- `Result` fixes only the sum Ne + Np. Every split with the same sum is degenerate, so it does not determine the individual windings. The English never points this out.

**FROM_WILD**
- The hypothesis is not vacuous here. Co-condensation gives ρe > 0 and ρp > 0, hence K > 0, and the law fails without it.
- That is its only contribution, a single positivity fact. Pressure, temperature, liquidity and metallicity are copied unchanged from hypothesis to conclusion.
- The physical content comes from `ringEnergy`, which is introduced in `Result` and not in the hypothesis. It already assumes opposite charges ±2e, pair masses 2me and 2mp, integer windings, rotating-frame kinetic energy and a free flux.
- Given that energy, the law is elementary: minimise a(x+φ)² + b(y−φ)² to get ab/(a+b)·(x+y)², then round to the nearest integer. It holds for any two positive weights and has nothing specific to megabar hydrogen.
- By the author's own `reverse` lemma, the staircase in a megabar metallic liquid implies that both species are condensed. `Result` is therefore essentially equivalent to the hypothesis, re-expressed through a chosen energy function.

**NOVELTY**
- The main prior work is E. Babaev and N. W. Ashcroft, "Violation of the London law and Onsager–Feynman quantization in multicomponent superconductors", Nature Physics 3 (2007), arXiv:0706.2411. It treats the rotational response of this same electron–proton two-condensate model of liquid metallic hydrogen.
- I read that paper through an automated extraction of the ar5iv HTML version, not line by line. According to that extraction:
  - Eq. 3 gives the critical rotation frequency as Ω_c ≈ [1/(R²(me+mp))]·log(R/a). It has the same me+mp scale and no explicit densities.
  - The vortex angular momentum is proportional to [(|Ψe|²/me)(|Ψp|²/mp)/(|Ψe|²/me+|Ψp|²/mp)]·(me+mp). This is the same reduced stiffness as K = ab/(a+b), multiplied by the mass sum.
  - Vortices of type (1, −1) carry no neutral superflow. This corresponds to only Ne + Np mattering.
  - The critical frequency is described as about that of a liquid of neutral Cooper pairs.
- The superfluid (neutral) mode and rotation-induced vortex lattice were already in Babaev, Sudbø and Ashcroft (2004), which is the hypothesis's own source.
- I did not find the exact ring statement "|Ne + Np − 2(me+mp)Ω| ≤ 1/2" written out. It is the thin-ring, flux-relaxed version of the known result, without the vortex-core logarithm. I count it as a routine corollary, not a new prediction.

**Searches**
- Babaev and Ashcroft, London law and Onsager–Feynman violation, rotation
- Rotating two-component superconductor, circulation quantum h/(2(me+mp)), critical angular velocity
- Metallic hydrogen rotation, "m_e+m_p", rotating-frame free energy

**URLs**
- https://arxiv.org/abs/0706.2411
- https://ar5iv.labs.arxiv.org/html/0706.2411
- https://www.nature.com/articles/nphys646
- https://meetings-archive.aps.org/mar/2008/l40/6
- https://arxiv.org/abs/cond-mat/0410408
- https://arxiv.org/abs/1307.1575

**Verdict:** not worth keeping as a discovery. It is a clean formalisation of a known effect in a toy ring model.
