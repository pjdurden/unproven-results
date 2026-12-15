# In some megabar metallic liquid state, a rotating hydrogen ring's flux-minimised energy repeats with rotation rate at exactly the multiples of ħ/(2(me+mp)R²)

- Hypothesis: #91 Metallic hydrogen is a superconducting superfluid ([file](../../hypotheses/091-metallic-hydrogen-is-a-superconducting-superfluid.md), [Lean](../../formal/H091.lean))
- Date: 2026-12-15
- Status: PROVED IN LEAN from the hypothesis (no extra axioms); Lean also proves a world where the result fails, so the modelling assumptions alone do not give it; Lean also proves the converse, so result and hypothesis are equivalent; not reviewed by a human
- Lean: [091-in-some-megabar-metallic-liquid-state-a-rotating-hydrogen-ri.lean](091-in-some-megabar-metallic-liquid-state-a-rotating-hydrogen-ri.lean)

## Result

Take a thin ring of radius R filled with dense hydrogen and spin it at angular velocity Ω. At each Ω, tune the magnetic flux through the hole to make the superfluid energy as low as possible. Call that lowest energy E(Ω).

**Claim.** There is a liquid, metallic state at pressure at least 1 Mbar and T > 0 in which, for every R > 0, the periods of E(Ω) are exactly the integer multiples of

Ω₀ = ħ / (2 (me + mp) R²).

- **No magnetic field can hide the rotation.** If only one species were condensed, a suitable flux would cancel the effect of any rotation, and E would be constant.
- **The period is universal.** It contains no density, temperature, pressure or Ginzburg-Landau coefficient. It contains only R, ħ and the mass 2(me + mp) of two hydrogen atoms. The ring responds as if its carriers were H₂ molecules, although the model has only separate electron pairs and proton pairs.
- **Size.** For R = 10 µm, Ω₀ is about 315 rad/s, or roughly 50 turns per second.

**Model.**
- The ring is thin and the flow is uniform.
- The two condensates couple only through the gauge field, as in the hypothesis.
- Each density is free to adjust to the flow, so depletion of the condensates is included.
- Energy is measured in the rotating frame. The centrifugal term of the total mass and the energy of the applied field itself are left out.
- Flux is in units of h/2e.

The general idea that rotation and magnetic field act differently on two-component superconductors is known from work by Babaev and Ashcroft. The statement here is the exact set of periods, with density depletion included.

## How it follows from the hypothesis

1. **Condensation fixes a positive rest density.** With β > 0, a species is condensed only if α < 0. Its free energy then has a unique minimum at r = -α/β > 0 (`cond_neg`, `exists_rest`, `rest_min`).
2. **Flux drops out of one combination of velocities.** Let s_e and s_p be the pair velocities relative to the ring, with winding numbers n and k. Electron and proton pairs have opposite charges, so the flux cancels in 2·me·R·s_e + 2·mp·R·s_p = ħ(n + k) - 2(me + mp)R²Ω (`slip_sum`).
3. **Off the multiples of Ω₀, some species must slip.** If Ω/Ω₀ is not an integer, the right side stays a fixed distance from 0 for all windings. So there is κ > 0 such that, for every flux and winding, me·s_e² ≥ κ or mp·s_p² ≥ κ (`core`, `slip_gap`).
4. **Slip costs a fixed energy.** A condensed species with slip energy at least κ per unit density lies above its rest energy by a fixed δ > 0, even if its density adjusts or vanishes (`gap`).
5. **So E(Ω) > E(0) off the multiples.** Both species are condensed, so whichever one slips pays the cost (`ground_lt`). A period τ satisfies E(τ) = E(0), hence τ is a multiple of Ω₀.
6. **Every multiple is a period.** Raising Ω by jΩ₀, the flux by j·me/(me + mp) and the proton winding by j leaves both slips unchanged. The sets of possible energies therefore coincide (`energies_sub`, `ground_shift`).

## Why the hypothesis is needed

Step 5 needs both condensates. If one species is not condensed, its equilibrium density is 0 and its slip costs nothing. The flux can then be chosen to stop the slip of the other species at any Ω. E is constant, every real number is a period, and the result fails (`ground_const`).

`needs` uses a world that is liquid and metallic everywhere, with condensed electrons and uncondensed protons. It fails there because the protons are not condensed, not because the liquid or metal is missing. `reverse` proves that the exact period set forces both species to be condensed. Step 6 alone holds in every world; the absence of any other period is what comes from the wild claim.

```lean
/-- Reduced Planck constant in SI units. -/
def hbar : ℝ := 6.62607015e-34 / (2 * Real.pi)

/-- Velocity, relative to a ring of radius `R` rotating at angular velocity `Ω`, of electron
    pairs (mass `2 me`, charge `-2e`) with winding number `n`, when the flux through the
    ring is `f` in units of `h / 2e`. -/
def slipE (w : World) (R Ω f : ℝ) (n : ℤ) : ℝ :=
  hbar * ((n : ℝ) + f) / (2 * w.me * R) - Ω * R

/-- The same for proton pairs (mass `2 mp`, charge `+2e`) with winding number `k`. -/
def slipP (w : World) (R Ω f : ℝ) (k : ℤ) : ℝ :=
  hbar * ((k : ℝ) - f) / (2 * w.mp * R) - Ω * R

/-- Energy density of the ring in the rotating frame: the GL free energy of each condensate
    plus its kinetic energy `(1/2) (2 m) ρ s^2` relative to the ring. -/
def ringEnergy (w : World) (P T R Ω f : ℝ) (n k : ℤ) (ρe ρp : ℝ) : ℝ :=
  (glFree (w.αe P T) (w.βe P T) ρe + w.me * ρe * slipE w R Ω f n ^ 2) +
    (glFree (w.αp P T) (w.βp P T) ρp + w.mp * ρp * slipP w R Ω f k ^ 2)

/-- All energies available at rotation rate `Ω`, over every flux, all winding numbers and
    all condensate densities `≥ 0`. -/
def energies (w : World) (P T R Ω : ℝ) : Set ℝ :=
  {E | ∃ (f : ℝ) (n k : ℤ) (ρe ρp : ℝ), 0 ≤ ρe ∧ 0 ≤ ρp ∧
    E = ringEnergy w P T R Ω f n k ρe ρp}

/-- Lowest energy of the rotating ring when the flux is tuned as well as possible. -/
def groundEnergy (w : World) (P T R Ω : ℝ) : ℝ := sInf (energies w P T R Ω)

/-- The rotation rate `ħ / (2 (me + mp) R^2)`. -/
def stepRate (w : World) (R : ℝ) : ℝ := hbar / (2 * (w.me + w.mp) * R ^ 2)

/-- In some megabar metallic liquid state, for every ring radius `R`, the periods of the
    flux-minimised energy as a function of rotation rate are exactly the integer
    multiples of `ħ / (2 (me + mp) R^2)`. -/
def Result (w : World) : Prop :=
  ∃ P T : ℝ, 1e11 ≤ P ∧ 0 < T ∧ w.isLiquid P T ∧ w.isMetal P T ∧
    ∀ R : ℝ, 0 < R → ∀ τ : ℝ,
      (∀ Ω : ℝ, groundEnergy w P T R (Ω + τ) = groundEnergy w P T R Ω) ↔
        ∃ j : ℤ, τ = (j : ℝ) * stepRate w R
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: NOT FOUND
NOTES:

**Match.**
- The headline sentence says what `Result` says: some P ≥ 10¹¹ Pa and T > 0, liquid and metallic, and for every R > 0 the set of periods is exactly {jΩ₀}.
- The minimisation over flux, windings and densities is stated. So are the omitted centrifugal and field energies.
- The size checks out: R = 10 µm gives about 315 rad/s, or 50 turns per second.
- The surrounding text has three blemishes, none in the claim itself:
  - "No magnetic field can hide the rotation" is too strong. At Ω = jΩ₀ a suitable flux hides it completely, so it should say "except at multiples of Ω₀".
  - The one-species statement (E constant) comes from the separate lemma `ground_const`, not from `Result`.
  - In Lean, me and mp are arbitrary reals with 0 < me < mp, so the 315 rad/s figure uses physical masses put in by hand.

**From the wild part.**
- The wild content is that electrons and protons are condensed at once, and this is what carries the result. If either species is uncondensed, its slip costs nothing, flux cancels the other's slip, E is constant and every τ is a period. The "only multiples" direction then fails.
- The `needs` counterexample keeps the liquid and metal and removes only proton condensation, which is the right test.
- Reservations:
  - The "every multiple is a period" direction holds in every world.
  - The value of Ω₀ comes from the modelling: pair charges ∓2e, integer windings and coupling only through the gauge field. The hypothesis supplies the energy cost that rules out other periods.
  - Pressure, temperature, liquid and metal are simply carried from hypothesis to result.
  - By `reverse`, the exact period set also forces both species to be condensed, so the two are close to equivalent. I do not count this as a restatement, because the result concerns a different, in principle measurable quantity and needs the flux-elimination and energy-gap argument.

**Novelty.** I did not find the exact period set, the flux-minimised ring energy, or the version with density depletion. The novelty is modest, because the ingredients are published:
- **Babaev & Ashcroft, Nature Physics 3, 530 (2007)** is the closest prior work.
  - It treats rotation of the same electron-proton system, using a cylinder with vortices.
  - It gives a vortex-entry threshold Ω_c ≈ log(R/a) / [R²(me+mp)], which has the same mass sum and R² scaling as Ω₀.
  - Its fractional circulations satisfy me·K_e + mp·K_p = constant, independent of density. That is essentially the `slip_sum` identity, so an expert could get Ω₀ in a few lines.
  - URLs: https://arxiv.org/abs/0706.2411 ; https://arxiv.org/html/0706.2411v1 ; https://www.nature.com/articles/nphys646
- **Babaev, Sudbø & Ashcroft (2004)** has the neutral mode in the gradient of φ_e + φ_p, uncoupled from the vector potential, and suggests rotation experiments. https://arxiv.org/abs/cond-mat/0410408
- **The 2005 observability paper** covers the co-directed superfluid mode and rotation-induced fractional flux. https://arxiv.org/pdf/cond-mat/0507605

**Searches.** I ran four:
- the 2007 paper by title
- a rotating two-component ring with period ħ/(2(me+mp)R²)
- the neutral-mode circulation quantum h/(2(me+mp)) in rings or cylinders, including neutron stars
- the mass sum combined with thin-ring Little-Parks rotation

None returned the ring period. I read the papers through an automated page reader, not line by line, so a passing remark could have been missed.

**Verdict.** Worth keeping as a clean, exact corollary of known two-component physics, not as a new effect. Cite the 2007 paper's Ω_c formula explicitly, and fix the "no magnetic field can hide the rotation" line.
