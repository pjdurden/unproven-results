# Dark matter crowds without any force: n particles share a 5 parsec ball at least n! · 0.9ⁿ times more often than chance

- Hypothesis: #76 Dark matter is a galaxy-sized quantum wave ([file](../../hypotheses/076-dark-matter-is-a-galaxy-sized-quantum-wave.md), [Lean](../../formal/H076.lean))
- Date: 2026-12-15
- Status: REJECTED
- Lean: [076-dark-matter-crowds-without-any-force-n-particles-share-a-5-p-try2.lean](076-dark-matter-crowds-without-any-force-n-particles-share-a-5-p-try2.lean)

## Result

Take a halo of free dark matter in which each particle's velocity is drawn independently from any distribution with speeds up to the typical halo speed. Pick any point, and any n places within 5 parsecs (about 16 light years) of it.

The chance of finding n dark matter particles at those n places is at least n! · 0.9ⁿ times the chance for unrelated particles of the same mean density.

- For 2 particles the factor is at least 1.62.
- For 10 particles it is above one million.
- It grows without limit as n grows.

No force acts between the particles. The velocity distribution is arbitrary: it may be lopsided, made of streams, or isotropic.

**What the Lean definitions say**
- Each particle of the species is a plane wave with phase m v·x / ħ.
- The joint state of several particles is summed over all exchanges, with sign (sign σ)^(2s), where s is the spin. This is the usual link between spin and statistics.
- `jointDensity` is the resulting joint density, in units where unrelated particles give 1. It is the n-point density of a free gas with random phases. A single fully coherent condensate is a different state and is not covered.
- The velocity distribution has finitely many possible values, with arbitrary weights.
- A sampled piece of dark matter belongs to the species with probability `fraction`. Otherwise it is unrelated to the rest and contributes a factor of 1.

Boson bunching is known physics for light and cold atoms. The content here is a bound for every n and every allowed velocity distribution, on a scale of parsecs.

## How it follows from the hypothesis

1. **Wavelength gives small phases.** The wavelength is at least 0.1 kpc, so m v / ħ is at most 2π / (0.1 kpc). Over 5 pc, every allowed plane wave turns by at most π/10 (`cos_large`).
2. **Averaged wave stays large.** Since cos θ ≥ 1 − θ²/2 and π² < 10, the velocity-averaged wave has modulus at least 0.95 anywhere within 5 pc of the centre (`mean_large`).
3. **Integer spin removes the signs.** All exchange signs equal 1. Moving the origin to the centre changes the n-particle amplitude only by a phase (`exchangeSign_boson`, `amplitude_norm`).
4. **Average of the amplitude.** Averaged over independent velocities, each of the n! exchange terms gives the same product of n averaged waves. The mean shifted amplitude is therefore n! times that product (`average_shifted`).
5. **Mean square beats squared mean.** The mean of |amplitude|² is at least |mean amplitude|², which is at least (n! · 0.95ⁿ)². Dividing by the normalisation n! gives at least n! · 0.9ⁿ, because 0.95² > 0.9 (`prod_lower`, `jensen`, `crowd_bound`).
6. **All of dark matter takes part.** Because the fraction is 1, all n sampled particles belong to the species, so the bound holds for dark matter as a whole (`main`).

## Why the hypothesis is needed

- **Boson (proved in Lean).** `needs` uses a particle with the same mass, speed, wavelength and fraction as an allowed one, but with spin 1/2. Two such particles at the same point have joint density 0, while Result demands at least 1.62.
- **Galactic wavelength (argument only, not in the Lean).** At 1 eV and 100 km/s the wavelength is a few millimetres. With two equal opposite streams, two bosons a quarter wavelength apart along the stream direction have factor exactly 1, so Result fails. The mass range enters the proof through this wavelength clause.
- **All of dark matter (argument only, not in the Lean).** If the fraction is 0, every factor is 1, below the required 1.62.

```lean
/-- Physical space, coordinates in metres. -/
abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

/-- Phase m v·x / hbar of a free particle with velocity `v` at position `x`,
    with m = massEV * eV / c^2. -/
def phase (w : World) (v x : Space) : ℝ :=
  w.massEV * eV / cLight ^ 2 / hbar * (inner ℝ v x : ℝ)

/-- Matter wave of a free particle with velocity `v`, at position `x`. -/
def planeWave (w : World) (v x : Space) : ℂ :=
  Complex.exp ((phase w v x : ℂ) * Complex.I)

/-- Sign picked up when identical particles are exchanged by `σ`:
    always 1 for integer spin, the sign of `σ` for half-integer spin. -/
def exchangeSign (w : World) {α : Type} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) : ℂ :=
  (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) ^ w.twiceSpin

/-- Amplitude for identical particles, labelled by `α`, with velocities
    `vel (m i)`, to be found at the places `x i`, summed over all exchanges. -/
def amplitude (w : World) {α ι : Type} [Fintype α] [DecidableEq α]
    (vel : ι → Space) (m : α → ι) (x : α → Space) : ℂ :=
  ∑ σ : Equiv.Perm α, exchangeSign w σ * ∏ i, planeWave w (vel (m i)) (x (σ i))

/-- Joint density of identical particles at the places `x i`, when each
    velocity is drawn independently and equals `vel a` with probability `P a`.
    Unit: the value 1 is the joint density of unrelated particles. -/
def jointDensity (w : World) {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι]
    (P : ι → ℝ) (vel : ι → Space) (x : α → Space) : ℝ :=
  ∑ m : α → ι, (∏ i, P (m i)) *
    (‖amplitude w vel m x‖ ^ 2 / ((Fintype.card α).factorial : ℝ))

/-- Contribution of the case in which exactly the particles in `S` belong to
    the species, while the others are unrelated to everything. -/
def crowdTerm (w : World) {ι : Type} [Fintype ι]
    (P : ι → ℝ) (vel : ι → Space) {n : ℕ} (x : Fin n → Space)
    (S : Finset (Fin n)) : ℝ :=
  w.fraction ^ S.card * (1 - w.fraction) ^ (n - S.card) *
    jointDensity w P vel (fun i : ↥S => x i)

/-- How many times more likely than chance it is to find `n` dark matter
    particles at the places `x i`. -/
def crowding (w : World) {ι : Type} [Fintype ι]
    (P : ι → ℝ) (vel : ι → Space) {n : ℕ} (x : Fin n → Space) : ℝ :=
  ∑ S : Finset (Fin n), crowdTerm w P vel x S

/-- For every velocity distribution with speeds up to the halo speed, `n` dark
    matter particles are found at any `n` places within 5 parsecs of a common
    point at least `n! * 0.9 ^ n` times more often than chance. -/
def Result (w : World) : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : ι → ℝ) (vel : ι → Space),
    (∀ a, 0 ≤ P a) → ∑ a, P a = 1 → (∀ a, ‖vel a‖ ≤ w.vHalo) →
    ∀ (n : ℕ) (x : Fin n → Space) (c : Space),
      (∀ i, dist (x i) c ≤ kpc / 200) →
      (n.factorial : ℝ) * 0.9 ^ n ≤ crowding w P vel x
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: KNOWN
NOTES:

**Verdict:** The statement is sound, but not worth keeping as a new result. It is the standard n! bunching of a random-phase Bose gas, evaluated at the fuzzy dark matter wavelength.

**MATCH**
- The body text states what `Result` says: any n, any n places within 5 pc of a common point, speeds up to `vHalo`, and factor n!·0.9ⁿ.
- The numbers check: 2·0.81 = 1.62, and 10!·0.9¹⁰ ≈ 1.27 million.
- The two main restrictions are disclosed: finitely many velocity values, and a random-phase gas rather than a coherent condensate.
- `jointDensity` expands to the permanent of the first-order coherence matrix, which is the correct n-point density for such a gas.
- **Headline wording:** "n particles share a 5 parsec ball" is true only for n given particles, or equivalently for the mean number of n-tuples. It is false as the probability that a ball holds at least n particles. At these masses a 5 pc ball holds an enormous number of particles, so that probability is already about 1. The headline should say "joint density at n points".

**FROM_WILD**
- The parsec scale rests on the galactic wavelength. The proof needs λ ≥ 0.1 kpc to keep phases within π/10 over 5 pc. With a millimetre wavelength, the two-stream example breaks `Result`.
- Integer spin is also needed, since the spin-1/2 case fails. `fraction = 1` is needed too.
- **Weak points:**
  - The n! comes entirely from the modelling (symmetrised plane waves with independent velocities). The hypothesis only sets the length scale, as a ball of radius λ_min/20.
  - The mass window does no work beyond the wavelength clause, and the 10 kpc upper limit is not needed.
- This is a close YES. The theorem is a scale-free bunching bound with a kiloparsec wavelength inserted, but its truth at 5 pc does depend on that wavelength.

**NOVELTY**

I ran four searches, covering:
- fuzzy dark matter with Hanbury Brown-Twiss and n-point correlations
- random-phase halos and density moments
- Derevianko's correlation functions
- permanent lower bounds for thermal bosons

Closest prior work:
- **Cheong, Rodd and Wang, "A Quantum Description of Wave Dark Matter"** (https://arxiv.org/abs/2408.04696). This is the closest match.
  - It treats dark matter bosons as indistinguishable within a coherence volume, for a general velocity distribution.
  - It finds an exponentially distributed density. The moments of an exponential distribution are ⟨ρⁿ⟩ = n!⟨ρ⟩ⁿ, which is the coincident-point case here. The paper derives the n! moment formula explicitly for the field's power spectrum.
  - Its section on higher-order coherence gives g⁽²⁾ = 1 + |g⁽¹⁾|², equal to 2 at zero separation, and links it to Hanbury Brown-Twiss.
- **Derevianko** (https://arxiv.org/abs/1605.09717). It adapts quantum optics to massive spin-0 dark matter. The field is Gaussian, so the two-point function fixes every N-point function. The coherence length is the de Broglie scale.
- **Masia-Roig et al.** (https://arxiv.org/abs/2202.02645). It proposes intensity interferometry for ultralight bosonic dark matter. I saw only the search summary, because the PDF text was unreadable.
- **Hui, "Wave Dark Matter"** (https://arxiv.org/abs/2101.11735) and **https://arxiv.org/abs/2004.01188**. These cover the random-phase halo model and exponential density statistics. I also read these only as search summaries.
- **Tamma and Laibacher** (https://arxiv.org/abs/1409.7426). It relates multiboson thermal correlations to permanents of positive semidefinite matrices, for arbitrary spectra. Search summary only.

I did not find the exact inequality n!·0.9ⁿ, uniform over velocity distributions and over points in a 5 pc ball. It follows in a few lines from the known permanent formula, Jensen's inequality and cos θ ≥ 1 − θ²/2. That makes it a packaged corollary, not a new physical prediction.
