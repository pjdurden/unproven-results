# Kiloparsec fuzzy dark matter waves force halo speeds between 100 m/s and 1% of light speed

- Hypothesis: #76 Dark matter is a galaxy-sized quantum wave ([file](../../hypotheses/076-dark-matter-is-a-galaxy-sized-quantum-wave.md), [Lean](../../formal/H076.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [076-kiloparsec-fuzzy-dark-matter-waves-force-halo-speeds-between-try1.lean](076-kiloparsec-fuzzy-dark-matter-waves-force-halo-speeds-between-try1.lean)

## Result

Suppose all of dark matter is an ultralight boson with mass from 1e-22 to 1e-20 eV, and its de Broglie wavelength in halos is between 0.1 and 10 kpc. Then the typical speed of its particles in galactic halos must satisfy

  100 m/s ≤ v_halo ≤ c/100.

This holds even though the model only assumes 0 < v_halo < c. The upper bound means the halo must be non-relativistic: speeds stay below 1% of c, so the Lorentz factor is within about 5e-5 of 1. The non-relativistic formula λ = 2πħ/(mv) is therefore consistent with itself. The lower bound means the halo cannot be cold to an arbitrary degree. A wave this light, confined to kpc scales, must move at least about 100 m/s. Observed galactic speeds of about 1e5 m/s fall inside this window.

## How it follows from the hypothesis

1. From the hypothesis, take m ≥ 1e-22, m ≤ 1e-20, and kpc/10 ≤ λ ≤ 10 kpc, with λ = 2πħc²/(m·eV·v).
2. The denominator m·eV·v is positive, so both wavelength bounds can be cleared of the fraction: (kpc/10)·m·eV·v ≤ 2πħc² ≤ 10·kpc·m·eV·v.
3. Since v > 0, the mass bounds give (m − 1e-22)·v ≥ 0 and (1e-20 − m)·v ≥ 0. So 1e-22·v ≤ m·v ≤ 1e-20·v.
4. Upper bound: combine the left inequality of step 2 with m·v ≥ 1e-22·v and π ≤ 4. This gives v ≤ 8ħc²/((kpc/10)·eV·1e-22) ≈ 1.53e6 m/s, which is below c/100 ≈ 3.0e6 m/s.
5. Lower bound: combine the right inequality of step 2 with m·v ≤ 1e-20·v and π > 3. This gives v ≥ 6ħc²/(10·kpc·eV·1e-20) ≈ 115 m/s, which is above 100 m/s.

Each bound needs both the mass range and the wavelength range: one sets the scale and the other closes the inequality.

## Why the hypothesis is needed

A World only requires 0 < v_halo < c. Take a spin-0 species with mass 1e-22 eV making up all of dark matter, but with v_halo = 1e7 m/s. That World is valid, yet its speed exceeds c/100, so Result fails. In this World the wavelength is about 0.012 kpc, below the 0.1 kpc floor, so the kiloparsec-wavelength part of the claim is exactly what rules it out.

```lean
/-- Halo particles move non-relativistically (below 1% of light speed)
    yet no slower than 100 m/s. -/
def Result (w : World) : Prop :=
  100 ≤ w.vHalo ∧ w.vHalo ≤ cLight / 100
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The formal `Result` says only that 100 ≤ v_halo ≤ c/100. The English says more.
  - The title says kpc fuzzy-dark-matter waves "force" halo speeds. That is a physical claim. All the proof shows is that the chosen numbers, put into the definition, give this speed range.
  - It says the non-relativistic formula λ = 2πħ/(mv) "is therefore consistent with itself." `Result` does not state or prove this. It also cannot hold for the model in general: `deBroglie` is non-relativistic by definition, so the check is circular.
  - "The halo cannot be cold to an arbitrary degree" is a physics reading of the chosen 10 kpc upper cutoff, not something the theorem shows.
  - "Observed galactic speeds of about 1e5 m/s fall inside this window" is outside the theorem.
  - The Lorentz-factor note (γ − 1 ≈ 5e-5 at c/100) is correct arithmetic but is also extra.
  - Because of these additions, the answer is NO.
- **FROM_WILD.** The result is just the de Broglie relation rearranged, v = h/(mλ), with numbers put in for the ranges.
  - 0.1 kpc ≤ λ ≤ 10 kpc and 1e-22 ≤ m ≤ 1e-20 eV give roughly 115 m/s ≤ v ≤ 1.5e6 m/s. That is bounding a product, not physics.
  - The wild part of the hypothesis is not used. That part is that dark matter really is a quantum wave at galactic scale, with soliton cores and small-scale suppression. The conjuncts `Even twiceSpin` (boson) and `fraction = 1` (all of dark matter) play no role in the proof.
  - The 0.1–10 kpc window is a choice of convention. The 100 m/s and c/100 bounds come straight from that choice and the stated mass range, so the result is a restatement of the hypothesis's own numbers.
  - The counterexample in the "why needed" section only shows that the wavelength bound is used, and that bound comes from the definition.
- **NOVELTY.** The relation is a standard textbook scaling. Hui's review gives λ_dB = 2π/(mv) = 0.48 kpc (1e-22 eV/m)(250 km/s / v), and HOTW frame fuzzy dark matter as m ~ 1e-22 eV with λ ~ 1 kpc. Turning that scaling around to get a speed range is trivial and contained in the known formula. Searched: "fuzzy dark matter de Broglie wavelength kpc 10^-22 eV velocity Hui Ostriker Tremaine Witten formula".
- **Verdict:** Not worth keeping. It is unit-conversion algebra presented as a physical consequence.

Sources:
- [Hui, Ostriker, Tremaine, Witten, arXiv:1610.08297](https://arxiv.org/abs/1610.08297v2)
- [ar5iv HTML version](https://ar5iv.labs.arxiv.org/html/1610.08297)
- [Hui review, arXiv:2101.11735](https://arxiv.org/pdf/2101.11735.pdf)
