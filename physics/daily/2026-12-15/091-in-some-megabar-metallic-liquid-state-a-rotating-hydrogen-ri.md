# In some megabar metallic liquid state, a rotating hydrogen ring's flux-minimised energy repeats with rotation rate at exactly the multiples of ħ/(2(me+mp)R²)

- Hypothesis: #91 Metallic hydrogen is a superconducting superfluid ([file](../../hypotheses/091-metallic-hydrogen-is-a-superconducting-superfluid.md), [Lean](../../formal/H091.lean))
- Date: 2026-12-15
- Status: PROVED IN LEAN from the hypothesis (no extra axioms); Lean also proves a world where the result fails, so the modelling assumptions alone do not give it; Lean also proves the converse, so result and hypothesis are equivalent; not reviewed by a human; rebuilt and re-read at 9pm
- Lean: [091-in-some-megabar-metallic-liquid-state-a-rotating-hydrogen-ri.lean](091-in-some-megabar-metallic-liquid-state-a-rotating-hydrogen-ri.lean)
- Paper (preprint): [091-in-some-megabar-metallic-liquid-state-a-rotating-hydrogen-ri.pdf](091-in-some-megabar-metallic-liquid-state-a-rotating-hydrogen-ri.pdf) ([LaTeX source](091-in-some-megabar-metallic-liquid-state-a-rotating-hydrogen-ri.tex)), DOI [10.5281/zenodo.25439590](https://doi.org/10.5281/zenodo.25439590)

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

## 9pm verification (clean Lean rebuild + separate agent)
Clean rebuild, axiom gate and kernel replay passed.

Blind reading:
I read this by hand and did not compile it. The derivations marked "consequence" are mine; the code neither states nor proves them.

## Bottom line

- Only two things are proved: some `World` satisfies `Hypothesis`, and some `World` does not.
- `Result` is only a definition. Nothing is proved about it, and nothing links it to `Hypothesis`.
- Consequence: for every `w`, `Result w` is logically equivalent to `Hypothesis w` (argument below).

## Definitions

**`glFree α β ρ`** is αρ + (β/2)ρ², for all real α, β, ρ. Neither ρ ≥ 0 nor β > 0 is required. Its value at ρ = 0 is 0.

**`GLCondensed α β`** says that some real σ ≥ 0 has ασ + (β/2)σ² < 0.
- If β ≥ 0, this holds exactly when α < 0. The critical case α = 0 is not condensed.
- If β < 0, it holds for every α, because the energy is unbounded below. `World` excludes this case.
- It mentions no order parameter, phase, stiffness, supercurrent or Cooper pair.

**`World`** consists of:
- Four arbitrary functions αe, βe, αp, βp : ℝ → ℝ → ℝ, with βe and βp strictly positive at every (P, T), including negative P and T.
- Two reals with 0 < me < mp. These are not the physical masses, and no ratio is fixed.
- Two arbitrary predicates, `isLiquid` and `isMetal`. They are unrelated to each other, to the coefficients, or to any meaning of "liquid" or "metal".

There are no continuity, thermodynamic or hydrogen-specific constraints. "Hydrogen", "electron", "proton", "Pa" and "K" appear only in names and comments.

**`Hypothesis w`** says there exist real P and T such that all of these hold at that same point:
- P ≥ 10¹¹ (exact, inclusive, with no upper bound)
- T > 0 (strict, with no upper bound)
- `isLiquid P T` and `isMetal P T`
- both species are `GLCondensed`, which here means exactly αe(P,T) < 0 and αp(P,T) < 0

One isolated point suffices. The masses and the values of β are irrelevant beyond β > 0. "Superconductor" and "superfluid" are not asserted separately; the only content is the two negative signs.

## The two theorems

**`sat`**: there exists a `World` satisfying `Hypothesis`. The witness has both α ≡ −1, both β ≡ 1, me = 1, mp = 1836, and both predicates always true, evaluated at P = 10¹¹, T = 1. This shows only that the definition is satisfiable.

**`notAlways`**: there exists a `World` not satisfying `Hypothesis`. The witness is the same except that `isLiquid` is always false. It fails only because nothing is labelled liquid; both species are still condensed everywhere. It therefore does not show that condensation can fail.

Together they say `Hypothesis` is neither contradictory nor automatic. They say nothing about real hydrogen.

## The ring definitions

**`hbar`** is exactly 6.62607015×10⁻³⁴ / (2π), a positive real with no units attached.

**`slipE`** is ħ(n+f)/(2·me·R) − ΩR, and **`slipP`** is ħ(k−f)/(2·mp·R) − ΩR. Here f, R and Ω are arbitrary reals, and n and k are arbitrary integers of any sign.
- At R = 0, Lean's x/0 = 0 makes both slips 0.
- Negative R is allowed and just flips the sign of both slips.

**`ringEnergy`** is the sum of the two GL energies plus me·ρe·slipE² + mp·ρp·slipP². The definition itself allows negative densities. It has no magnetic-field energy and no direct coupling between species. The species interact only through the shared f.

**`energies w P T R Ω`** is the set of all `ringEnergy` values over every real f, all integers n and k, and all real ρe, ρp ≥ 0. The densities are minimised over, not fixed at their equilibrium values.

**`groundEnergy`** is the real `sInf` of that set.
- Real `sInf` returns the junk value 0 for an empty set or one unbounded below. Neither occurs here: the set is nonempty, and because β > 0 it is bounded below by −αe²/(2βe) − αp²/(2βp).
- So it is a genuine infimum for every P, T, R, Ω, and in fact it is attained.
- At R = 0 it does not depend on Ω.

**`stepRate w R`** is ħ/(2(me+mp)R²). It is positive for R ≠ 0 and takes the junk value 0 at R = 0.

## `Result w`

It says there exist P ≥ 10¹¹ and T > 0, with `isLiquid P T` and `isMetal P T`, such that for every R > 0 and every real τ:

> [for all real Ω, groundEnergy(Ω + τ) = groundEnergy(Ω)] **if and only if** [τ = j · ħ/(2(me+mp)R²) for some integer j]

- P and T are chosen first, so one state must work for every R. R ranges over all positive reals, however small or large.
- Ω ranges over all reals, including 0 and negatives.
- τ and j may be zero or negative. τ = 0 satisfies both sides trivially.
- R > 0 and me + mp > 0 mean no division by zero is reached.
- The "only if" direction excludes every other period. A `groundEnergy` constant in Ω therefore makes the statement **false**, since every τ would be a period.
- Condensation is not mentioned in `Result`.

## Consequence: `Result w ↔ Hypothesis w`

Write s_e and s_p for the slips and Ω₀ for `stepRate`. Minimising over the densities gives

−[max(0, −αe − me·s_e²)]²/(2βe) − [max(0, −αp − mp·s_p²)]²/(2βp).

Since f is free, the only constraint on the slips is

me·s_e + mp·s_p = (me+mp)·R·(NΩ₀ − Ω), where N = n + k is any integer.

1. **The "if" direction is automatic.** Shifting Ω by jΩ₀ just relabels N. This holds for every world, every (P, T) and every R > 0.
2. **Both α < 0.** The absolute minimum requires s_e = s_p = 0, which is possible exactly when Ω is an integer multiple of Ω₀. A period τ must send the minimum at Ω = 0 to another minimum, so τ ∈ Ω₀ℤ. The biconditional holds for every R > 0.
3. **Either α ≥ 0.** That species contributes 0, and f can be tuned to make the other's slip 0. The energy is then constant in Ω, so τ = Ω₀/2 is a period but not an integer multiple of Ω₀. The biconditional fails for every R > 0.

So the periodicity clause at (P, T) is equivalent to αe(P,T) < 0 and αp(P,T) < 0, and the same (P, T) witnesses both statements. `Result` looks like a separate physical prediction, but within this model it restates `Hypothesis`. The condition me < mp plays no role beyond making mp positive.

Referee:
MATCH: YES
FROM_WILD: YES
NOVELTY: NOT FOUND

NOTES:

**MATCH**
- The headline claim is what `Result` says: there is one state with P ≥ 10¹¹ and T > 0, liquid and metallic. In it, for every R > 0, the set of periods of the flux-minimised energy is exactly ℤ·ħ/(2(me+mp)R²).
- The existential over states, the order of quantifiers (one state for all R) and the "exactly" (an iff) all carry over. The density adjustment, rotating frame and omitted field and centrifugal energies are disclosed.
- The number checks out: R = 10 µm gives about 315 rad/s, or about 50 turns per second, using the real masses. In Lean, me and mp are only constrained by 0 < me < mp, so this figure is an illustration, not part of the theorem.
- Two phrases are loose, but they are commentary:
  - "No magnetic field can hide the rotation" is false at integer multiples of Ω₀, where a suitable flux does cancel both slips. It should say "except at multiples of Ω₀".
  - "As if its carriers were H₂ molecules" is an interpretation. It means only that the mass 2(me+mp) appears.

**FROM_WILD**
- The wild part is that electrons and protons are condensed at the same time, and the result needs exactly that. If either species has α ≥ 0, its density goes to 0. The free flux then cancels the other species' slip, the energy is constant in Ω, every real number is a period, and `Result` fails.
- The counterworld `needs` removes only the proton condensate and keeps the liquid and the metal, so it is the right test.
- **Strongest objection:** within the model, `Result w ↔ Hypothesis w`, so this could be called a restatement. I reject that. The hypothesis is two sign conditions on GL coefficients, while the result is the period spectrum of a rotating ring. Linking them takes flux elimination, a uniform slip gap and an energy gap that survives depletion. This is an observable signature that happens to be sharp in both directions.
- **What does not come from the wild claim:**
  - The value of Ω₀ and the fact that its multiples are periods hold in every world. They come from the assumed ring energy, the opposite charges and integer winding. Only the absence of other periods uses the hypothesis.
  - `isLiquid` and `isMetal` are passed through as labels and do no work.
  - The result tests two-species condensation in general, not anything specific to hydrogen or to megabar pressure.

**NOVELTY**
- I found no source stating the exact period set, the rate ħ/(2(me+mp)R²), or the flux-minimised ring energy with density depletion. It is still close to known work, and a specialist could call it a short corollary.
- **Closest prior work:** Babaev and Ashcroft, "Violation of the London law and Onsager-Feynman quantization in multicomponent superconductors", Nature Physics 3, 530 (2007), https://arxiv.org/abs/0706.2411.
  - It covers the rotational response of liquid metallic hydrogen, a neutral co-directed mode that does not couple to the gauge field, and vortices with winding in the phase sum.
  - It gives a critical rotation rate Ω_c ≈ log(R/a)/[R²(me+mp)], with ħ = 1. That is the same mass and radius scaling, but it is a vortex-entry threshold in a bulk sample, not a ring period.
  - The circulation quanta it states for each species depend on density, unlike the universal period here.
  - Any write-up must cite this paper and claim only the exact, density-independent period set and its converse.
- **Source paper:** Babaev, Sudbø and Ashcroft, https://arxiv.org/abs/cond-mat/0410408. The PDF did not decode, so I did not check its full text. Search summaries describe its co-directed superfluid mode and counter-directed superconducting mode.
- **Related results that surfaced, not read in full:**
  - https://arxiv.org/abs/cond-mat/0411761 (N-component London superconductor)
  - https://arxiv.org/abs/cond-mat/0507605 (observability of a metallic superfluid)
  - https://arxiv.org/abs/2203.12194 (topological defects in multicomponent superconductors)
  - https://arxiv.org/abs/cond-mat/9906314 (Aharonov-Bohm effect for an exciton on a ring)
- **Searches run:**
  - the title of the 2007 paper with "liquid metallic hydrogen"
  - rotating ring, two-component, period ħ/(2(me+mp)R²)
  - neutral-mode circulation h/(m1+m2) independent of density
  - exciton or two-component ring, rotation periodicity and total mass
- **Limit:** I read the 2007 paper through an automated page extraction, not line by line. NOT FOUND means not found in these four searches, not proven absent.
