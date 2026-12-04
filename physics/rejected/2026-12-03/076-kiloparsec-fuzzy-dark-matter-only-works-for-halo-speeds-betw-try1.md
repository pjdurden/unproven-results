# Kiloparsec fuzzy dark matter only works for halo speeds between 100 m/s and 1600 km/s

- Hypothesis: #76 Dark matter is a galaxy-sized quantum wave ([file](../../hypotheses/076-dark-matter-is-a-galaxy-sized-quantum-wave.md), [Lean](../../formal/H076.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [076-kiloparsec-fuzzy-dark-matter-only-works-for-halo-speeds-betw-try1.lean](076-kiloparsec-fuzzy-dark-matter-only-works-for-halo-speeds-betw-try1.lean)

## Result
In any world where the hypothesis holds, the typical speed of dark-matter particles in galactic halos must satisfy

100 m/s ≤ v_halo ≤ 1.6 × 10^6 m/s.

The upper end of this window is about 0.53% of the speed of light. The particles are therefore non-relativistic, which means the non-relativistic de Broglie formula used to state the hypothesis is self-consistent. The window contains the velocity dispersions of dwarf galaxies (around 10 km/s), the Milky Way (around 200 km/s) and galaxy groups. Systems whose particles move faster than about 1600 km/s cannot host a kiloparsec-wavelength boson in the claimed mass range. The same is true of any system with speeds below 100 m/s.

## How it follows from the hypothesis
1. The hypothesis gives the mass bounds 10^-22 eV ≤ m ≤ 10^-20 eV and the wavelength bounds kpc/10 ≤ λ ≤ 10 kpc, where λ = 2πħc² / (m·eV·v).
2. The denominator D = m·eV·v is positive, so both wavelength bounds can be cleared of the division. This gives (kpc/10)·D ≤ 2πħc² and 2πħc² ≤ 10 kpc·D.
3. Lower bound on v: the upper mass bound gives m·v ≤ 10^-20·v. With π > 3, we get 6ħc² < 2πħc² ≤ 10 kpc·eV·10^-20·v. Since 6ħc² ≈ 5.69 × 10^-17 J·m and 10 kpc·eV·10^-20 ≈ 4.94 × 10^-19 J·m·s/m, it follows that v > 100 m/s.
4. Upper bound on v: the lower mass bound gives m·v ≥ 10^-22·v. With π ≤ 4, we get (kpc/10)·eV·10^-22·v ≤ 2πħc² ≤ 8ħc² ≈ 7.58 × 10^-17. The coefficient on the left is about 4.94 × 10^-23, so v ≤ 1.54 × 10^6 m/s < 1.6 × 10^6 m/s.

## Why the hypothesis is needed
The model World only requires 0 < v < c. A world with v = 10^8 m/s satisfies every structural assumption but breaks the upper bound, so the result is false without the hypothesis. The speed window comes entirely from combining the claimed boson mass window with the claimed kiloparsec wavelength.

```lean
/-- Halo particle speeds lie between 100 m/s and 1600 km/s
    (in particular they are below 0.6% of the speed of light). -/
def Result (w : World) : Prop :=
  100 ≤ w.vHalo ∧ w.vHalo ≤ 1.6e6
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The Lean `Result` says only that 100 ≤ vHalo ≤ 1.6e6 m/s. The English adds several claims Lean does not prove:
  - It says the particles are therefore non-relativistic, so the formula is "self-consistent". This is circular. `deBroglie` already uses the non-relativistic λ = 2πħ/(mv), and `World` builds in v < c, so the result cannot confirm that formula.
  - It says the window contains the dispersions of dwarfs, the Milky Way and galaxy groups. That is outside knowledge, not part of `Result`.
  - It says faster systems "cannot host" such a boson, and the title says the model "only works" in this window. Both turn a bound that applies inside the model into a physical exclusion claim.
  - Step 3 claims v > 100 strictly; `Result` only gives ≥.
  
  The numbers are correct: the actual bounds are about 120 m/s and 1.2e6 m/s, so the stated window is a loose wrapper around them. But the English claims more than the formal statement.
- **FROM_WILD.** The result is just interval arithmetic on λ = 2πħc²/(m·eV·v). Solving for v gives v = 2πħc²/(m·eV·λ). Plugging in m ∈ [1e-22, 1e-20] eV and λ ∈ [0.1, 10] kpc gives the window directly.
  - Two of the four parts of `Hypothesis` are never used: boson-ness (`Even twiceSpin`) and "all of dark matter" (`fraction = 1`).
  - The wild part is the physical claim that dark matter *is* such a boson and forms halo-scale quantum waves. None of that is used. Any particle you simply assign a mass in that range and a kpc wavelength would give the same speed window, boson or fermion, all of dark matter or a trace.
  - The "Why the hypothesis is needed" argument only shows the two numeric windows are needed. It does not show the physics is.
  - So this is a restatement or rearrangement of the definition, i.e. a trivial use of the hypothesis.
- **NOVELTY.** The scaling is standard in the literature: λ_dB ≈ 1.92 kpc × (10⁻²² eV/m) × (10 km/s / v). This is the reduced ħ/(mv) form. Lean's 2πħ/(mv) is 2π times larger. The kpc wavelength at galactic speeds is exactly how Hui et al. motivate the 10⁻²² eV mass. Searched: "fuzzy dark matter de Broglie wavelength 1.92 kpc 10^-22 eV 10 km/s Hui Ostriker Tremaine Witten".
  - https://arxiv.org/abs/1610.08297 (Hui, Ostriker, Tremaine, Witten 2017: "λ ~ 1 kpc" for m ~ 1e-22 eV)
  - https://arxiv.org/pdf/2007.15539 (review giving the 1.92 kpc × m22⁻¹ × (v/10 km/s)⁻¹ formula)
  - https://arxiv.org/pdf/2410.03635 (COZMIC I, same scaling credited to Hui et al.)
- **Verdict:** not worth keeping. The result is a known kinematic rearrangement, and the physical claim in the hypothesis plays no role in it.
