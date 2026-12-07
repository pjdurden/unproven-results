# Kiloparsec-wave dark matter forces halo speeds between 100 m/s and 1% of light speed

- Hypothesis: #76 Dark matter is a galaxy-sized quantum wave ([file](../../hypotheses/076-dark-matter-is-a-galaxy-sized-quantum-wave.md), [Lean](../../formal/H076.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [076-kiloparsec-wave-dark-matter-forces-halo-speeds-between-100-m-try1.lean](076-kiloparsec-wave-dark-matter-forces-halo-speeds-between-100-m-try1.lean)

## Result
If dark matter is a boson with mass between 1e-22 and 1e-20 eV and a de Broglie wavelength between 0.1 and 10 kpc in halos, then the typical halo speed v must satisfy

100 m/s ≤ v ≤ c/100.

So halo particles are necessarily far from relativistic, and the formula λ = 2πħ/(mv) is applied self-consistently. They also cannot be arbitrarily cold: the halo needs a random speed of at least about 100 m/s. Neither bound is an input. The `World` only assumes 0 < v < c. The window comes from combining the mass range with the kiloparsec wavelength.

## How it follows from the hypothesis
1. Write D = m·eV·v, which is positive because m > 0 and v > 0. The wavelength is λ = 2πħc²/D.
2. Multiply the lower wavelength bound kpc/10 ≤ 2πħc²/D through by D. This gives (kpc/10)·eV·(m v) ≤ 2πħc².
3. Multiply the upper wavelength bound 2πħc²/D ≤ 10 kpc through by D. This gives 2πħc² ≤ 10·kpc·eV·(m v).
4. The mass window m ≥ 1e-22 gives m v ≥ 1e-22 v. The bound m ≤ 1e-20 gives m v ≤ 1e-20 v. Both use v > 0.
5. Use π ≤ 4 in step 2 together with step 4. This gives v ≤ 80ħc²/(1e-22·eV·kpc) ≈ 1.53e6 m/s, which is below c/100 ≈ 3.0e6 m/s.
6. Use π > 3 in step 3 together with step 4. This gives v ≥ 6ħc²/(10·1e-20·eV·kpc) ≈ 115 m/s, which is above 100 m/s.

## Why the hypothesis is needed
On its own, a `World` allows any speed in (0, c). A world with v = 1e8 m/s (about c/3) satisfies every field constraint and breaks the upper bound. The bound appears only when the boson mass is pinned to 1e-22 to 1e-20 eV and the wavelength is pinned to the kiloparsec scale. Together these fix the momentum m·v, and with it the speed.

```lean
/-- Halo particles move non-relativistically (at most 1% of light speed)
    but are not arbitrarily cold (at least 100 m/s). -/
def Result (w : World) : Prop :=
  100 ≤ w.vHalo ∧ w.vHalo ≤ cLight / 100
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English headline and the Result both say 100 m/s ≤ v ≤ c/100, so the English claims what Result says and no more. Two English remarks go a little further than Result proves, but they don't change the verdict. First, "the formula is applied self-consistently" overstates things: `deBroglie` uses the non-relativistic formula h/(mv) by definition, so concluding v ≪ c from it is circular. The relativistic form h/(γmv) is never considered. Second, the derived window (about 115 m/s to 1.5×10⁶ m/s) is wider than the claim suggests. The written bounds are just loose roundings of it.
- **From the wild part: no.** The Result is simple algebra on the definition λ = 2πħc²/(m·eV·v). If m is in [a, b] and λ is in [L₁, L₂], then v is in [2πħc²/(b·eV·L₂), 2πħc²/(a·eV·L₁)]. You only need positivity and the bounds 3 < π ≤ 4.
  - The physically wild part is never used: that dark matter really is a coherent wave on galactic scales, with soliton cores and suppressed small halos. The conditions `Even twiceSpin` and `fraction = 1` play no part in the proof and are decorative.
  - Swap in any particle and any length window and the same inversion gives a speed window. The kpc window in the Hypothesis was itself picked because halo speeds are about 10–100 km/s, so the Result just reads that input back out.
  - The window is also physically empty. It spans four orders of magnitude and holds every observed halo velocity dispersion (about 10–300 km/s) with a lot of room to spare. Nothing could test it.
- **Novelty: known.** The standard fuzzy-dark-matter relation is λ_dB/2π = ħ/(mv) = 1.92 kpc × (10⁻²² eV/m) × (10 km/s / v). It appears in Hui–Ostriker–Tremaine–Witten 2017 and is reused routinely. With it, the speed window is a one-line rearrangement. Search: "fuzzy dark matter de Broglie wavelength 1.92 kpc (10^-22 eV/m)(10 km/s/v)".
- **Verdict: not worth keeping.** The Result follows from a definition plus numeric windows, not from the hypothesis, and it is a trivial rearrangement of a textbook formula.

Sources:
- [Hui, Ostriker, Tremaine, Witten ,  Ultralight scalars as cosmological dark matter (arXiv:1610.08297)](https://arxiv.org/pdf/1610.08297)
- [Dark matters on the scale of galaxies (arXiv:2007.15539)](https://arxiv.org/pdf/2007.15539)
- [COZMIC I (arXiv:2410.03635)](https://arxiv.org/pdf/2410.03635)
- [Cosmological Simulation for Fuzzy Dark Matter Model (arXiv:1809.09848)](https://arxiv.org/pdf/1809.09848)
