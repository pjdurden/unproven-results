# Dark matter density read on a grid finer than 25 parsecs fixes the density everywhere

- Hypothesis: #76 Dark matter is a galaxy-sized quantum wave ([file](../../hypotheses/076-dark-matter-is-a-galaxy-sized-quantum-wave.md), [Lean](../../formal/H076.lean))
- Date: 2026-12-15
- Status: REJECTED
- Lean: [076-dark-matter-density-read-on-a-grid-finer-than-25-parsecs-fix-try3.lean](076-dark-matter-density-read-on-a-grid-finer-than-25-parsecs-fix-try3.lean)

## Result

Take one instant and a cubic grid of points with any spacing below 25 parsecs. The grid only has to fill one octant of space, starting from any corner c. If two possible dark matter halos have the same density at every grid point, they have the same density at every point of space. This covers the gaps between grid points and the seven octants that were never sampled.

No structure can hide between the grid points: no clump, hole or stream of any size. For ordinary cold particles this is false, because a clump can always sit between the samples.

**What a halo is here.** It is any finite superposition of matter waves with speeds up to the halo speed, with arbitrary complex amplitudes. It may also be a sum of any finite number of such densities, which covers mixed states and several field components. Any part of the dark matter that is not this species may have any nonnegative profile. The statement concerns a single snapshot, so it uses no equation of motion and no assumption about gravity.

**What is idealised.** The number of velocities is finite and the readings are exact. The theorem gives uniqueness, not a noise-tolerant reconstruction. Extrapolating far outside the sampled octant would be very sensitive to errors.

**Sharpness.** The theorem `sharpness` proves that the property forces the species to be all of the dark matter and its de Broglie wavelength to be at least 0.1 kpc. The 25 parsec figure is therefore exactly one quarter of the shortest wavelength the hypothesis allows. This is not a full converse: the property does not force integer spin, the mass window, or the 10 kpc upper limit.

## How it follows from the hypothesis

1. The hypothesis says the species is all of the dark matter, so the total density is the wave density alone (`main`, step `ht`).
2. The wavelength is at least 0.1 kpc. Since (m/ħ)·vHalo = 2π/λ, a spacing a < 25 pc gives 2·(m/ħ)·vHalo·a < π (`deBroglie_mul`, step `hb`).
3. The density is a squared modulus, so it is a finite sum of oscillations whose wave vectors are differences (m/ħ)(v − v′) (`density_expand`).
4. By step 2, each component of such a wave vector, multiplied by the spacing, lies strictly between −π and π (`freq_bound`).
5. Two different wave vectors in that range therefore give different oscillations on the grid (`cis_inj`, used in `spread`).
6. Different oscillations on the grid points n ∈ ℕ³ are linearly independent. This is proved by induction on their number, using shifts of the grid (`indep`).
7. Subtract the two halo densities and collect equal wave vectors (`collect`). The difference vanishes on the grid, so every collected coefficient is zero, and the difference vanishes everywhere (`spread`, `main`).

## Why the hypothesis is needed

- **Wavelength.** If λ < 0.1 kpc, take the spacing a = λ/4, which is below 25 pc. Two opposite streams at the halo speed, with relative amplitude i or −i, have densities 2 + 2 sin(4πx/λ) and 2 − 2 sin(4πx/λ). Both equal 2 at every grid point, but halfway between the first two they are 4 and 0.
- **Failing world.** `needs` uses a boson of mass 1 eV that is all of the dark matter and moves at 100 km/s. Its wavelength is a few millimetres, so the result fails.
- **Fraction.** If the species is only part of the dark matter, the rest can differ where nothing was sampled, and the result fails again.
- **Clauses not used.** The proof does not use integer spin, the mass window, or the 10 kpc upper limit. The wild content doing the work is that the wavelength is galactic and that this species is all of the dark matter.

```lean
/-- Positions (metres) and velocities (m/s), as three Cartesian components. -/
abbrev Vec : Type := Fin 3 → ℝ

/-- Dot product. -/
def dot (u x : Vec) : ℝ := ∑ i, u i * x i

/-- Length of a velocity vector. -/
def speed (v : Vec) : ℝ := Real.sqrt (∑ i, v i ^ 2)

/-- m / hbar in SI units, with m = massEV * eV / c^2. A particle of velocity
    `v` has wave vector `kap w * v`. -/
def kap (w : World) : ℝ := w.massEV * eV / cLight ^ 2 / hbar

/-- Phase m v·x / hbar of a matter wave with velocity `v` at position `x`. -/
def phase (w : World) (v x : Vec) : ℝ := kap w * dot v x

/-- Matter wave of velocity `v` at position `x`. -/
def planeWave (w : World) (v x : Vec) : ℂ :=
  Complex.exp ((phase w v x : ℂ) * Complex.I)

/-- The state of the species at one instant: finitely many velocities, none
    faster than the halo speed, and finitely many independent wave functions
    (one for a pure condensate, several for mixed states or several field
    components), each with arbitrary complex amplitudes. -/
structure Snapshot (w : World) : Type where
  streams : ℕ
  vel : Fin streams → Vec
  vel_le : ∀ j, speed (vel j) ≤ w.vHalo
  parts : ℕ
  amp : Fin parts → Fin streams → ℂ

/-- The wave function number `s` of a snapshot. -/
def wave (w : World) (h : Snapshot w) (s : Fin h.parts) (x : Vec) : ℂ :=
  ∑ j, h.amp s j * planeWave w (h.vel j) x

/-- Density profile of the species: sum of the squared moduli. -/
def waveDensity (w : World) (h : Snapshot w) (x : Vec) : ℝ :=
  ∑ s, ‖wave w h s x‖ ^ 2

/-- Total dark matter density: the species weighted by its fraction, plus the
    remaining dark matter with an arbitrary profile `other`. -/
def totalDensity (w : World) (h : Snapshot w) (other : Vec → ℝ) (x : Vec) : ℝ :=
  w.fraction * waveDensity w h x + (1 - w.fraction) * other x

/-- Point number `n` of the cubic grid with corner `c` and spacing `a`.
    Only n = 0, 1, 2, ... is used along each axis, so the grid fills one octant. -/
def gridPoint (c : Vec) (a : ℝ) (n : Fin 3 → ℕ) : Vec :=
  fun i => c i + a * (n i : ℝ)

/-- For every grid spacing below 25 parsecs: two dark matter halos whose
    densities agree at the grid points have the same density everywhere. -/
def Result (w : World) : Prop :=
  ∀ a : ℝ, 0 < a → a < kpc / 40 →
    ∀ (c : Vec) (h₁ h₂ : Snapshot w) (o₁ o₂ : Vec → ℝ),
      (∀ x, 0 ≤ o₁ x) → (∀ x, 0 ≤ o₂ x) →
      (∀ n : Fin 3 → ℕ,
        totalDensity w h₁ o₁ (gridPoint c a n) =
          totalDensity w h₂ o₂ (gridPoint c a n)) →
      ∀ x : Vec, totalDensity w h₁ o₁ x = totalDensity w h₂ o₂ x
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**Verdict: not worth keeping.** This is the Nyquist sampling theorem with a fuzzy dark matter (FDM) length scale put in.

**1. MATCH: yes, with caveats**
- The body text states the actual content of `Result`: one snapshot, finitely many velocities capped at vHalo, exact readings, an octant grid, spacing strictly below kpc/40, and uniqueness only. The λ/4 counterexample is also right.
- The headline alone overstates it. It drops the finite-superposition, hard speed cap and exact-data conditions.
- "No clump, hole or stream of any size" holds only inside that restricted class. A finite sum of plane waves is almost periodic, so it never describes a localized halo.
- `World` calls vHalo a "typical speed", but `Snapshot` uses it as a strict maximum. Real halos have a velocity distribution, so a typical speed does not give a sharp band limit.
- Both halos share the same particle mass and the same vHalo, and the text does not say so.
- The arbitrary `other` profile has no effect under the hypothesis, because fraction = 1 multiplies it by zero.
- I was not shown the Lean code for `sharpness` or `needs`, so I am not vouching for those claims.

**2. FROM_WILD: no**
- **The wave behaviour is assumed in the model.** `Snapshot`, `wave` and `waveDensity` make the species a band-limited sum of plane waves in every world, including the 1 eV one. The hypothesis does not supply this.
- **The rest is known mathematics.** A squared modulus of waves with |k| ≤ K has frequencies up to 2K. Sampling finer than π/(2K) = λ/4 therefore fixes it. This holds for any wave of any wavelength.
- **The hypothesis supplies only two inputs.** One is fraction = 1, which deletes the `other` term. The other is λ ≥ 0.1 kpc, which turns "a < λ/4" into "a < 25 pc".
- **The 25 pc figure is a convention.** It is one quarter of the 0.1 kpc cutoff the author chose for "kiloparsec scale". It is not a physical prediction.
- **The sharpness and failing-world arguments do not rescue it.** They show that the numerical threshold matters, which is true of any sampling theorem. The boson clause, the mass window and the upper wavelength limit are unused, as the author admits.

**3. NOVELTY: known in substance**

I did not find this exact statement: a 25 pc octant grid giving uniqueness of the FDM density. Its ingredients are all established:
- **FDM grid criterion:** May & Springel require Δx < πħ/(m v_max) = ½ λ_dB(v_max), and say velocities at or above v_max "cannot be represented in a simulation with resolution Δx". This is the same band-limit condition for the wave function. Going to the density doubles the bandwidth and gives λ/4. The paper does not mention Nyquist or state the λ/4 density version. https://arxiv.org/abs/2101.01828
- **Same bound elsewhere:** according to a search summary (I did not open the paper), it also appears in https://arxiv.org/abs/2411.16500
- **Nyquist and the de Broglie scale in FDM simulations:** also from a search summary only, https://arxiv.org/abs/1810.01915
- **Halos as superpositions of waves:** standard, for example https://arxiv.org/abs/2109.06125 (search summary only).
- **Uniqueness of multivariate exponential sums from integer-grid samples:** the standard setting of multivariate Prony theory, proved by a Vandermonde rank argument. https://arxiv.org/abs/1506.00450

Searches run:
- FDM with Nyquist sampling, grid spacing and de Broglie resolution
- FDM plane-wave superposition with a density power spectrum cutoff
- fuzzy or wave dark matter with the Shannon sampling theorem
- multivariate exponential sums sampled on N^d (Prony/Nyquist)
