# Fuzzy dark matter at the kiloparsec scale pins halo speeds between 100 m/s and c/150

- Hypothesis: #76 Dark matter is a galaxy-sized quantum wave ([file](../../hypotheses/076-dark-matter-is-a-galaxy-sized-quantum-wave.md), [Lean](../../formal/H076.lean))
- Date: 2026-12-01
- Status: REJECTED
- Lean: [076-fuzzy-dark-matter-at-the-kiloparsec-scale-pins-halo-speeds-b-try1.lean](076-fuzzy-dark-matter-at-the-kiloparsec-scale-pins-halo-speeds-b-try1.lean)

## Result
If all of dark matter is a boson with mass between 1e-22 and 1e-20 eV, and its de Broglie wavelength in halos is between 0.1 and 10 kpc, then the typical halo speed v must satisfy

100 m/s ≤ v ≤ c/150 (about 2000 km/s).

So the halo particles must move non-relativistically, below about 0.7% of light speed. That is what makes the non-relativistic de Broglie formula consistent with itself. The halo also cannot be nearly cold: its speed must be at least 100 m/s. The `World` structure itself only requires 0 < v < c.

## How it follows from the hypothesis
1. Take the mass window m ∈ [1e-22, 1e-20] eV and the wavelength window λ ∈ [kpc/10, 10 kpc] from the hypothesis.
2. The quantity m·eV·v is positive. So λ = 2πħc²/(m·eV·v) can be cleared of its denominator, giving two inequalities:
   - (kpc/10)·m·eV·v ≤ 2πħc²
   - 2πħc² ≤ 10·kpc·m·eV·v
3. Upper bound: use m ≥ 1e-22, through (m − 1e-22)·v ≥ 0, and π ≤ 4. Then (kpc/10)·1e-22·eV·v ≤ 8ħc², which gives v ≤ 1.54e6 m/s. That is below c/150 ≈ 2.0e6 m/s.
4. Lower bound: use m ≤ 1e-20, through (1e-20 − m)·v ≥ 0, and π > 3. Then 6ħc² < 10·kpc·1e-20·eV·v, which gives v > 115 m/s. That is at least 100 m/s.
5. With the constants written out as exact SI numbers, each bound reduces to linear arithmetic in v, m·v and π, which `nlinarith` solves.

## Why the hypothesis is needed
The model allows any halo speed below c. A world with speed v = 1e8 m/s (a third of light speed) and mass 1 eV is a valid `World`, and it breaks the upper bound. The speed limit comes only from linking the ultralight mass window to a kiloparsec-scale wavelength.

```lean
/-- Halo particle speeds are bounded: at least 100 m/s and at most c/150. -/
def Result (w : World) : Prop :=
  100 ≤ w.vHalo ∧ w.vHalo ≤ cLight / 150
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** Result is `100 ≤ vHalo ∧ vHalo ≤ cLight/150`, and the English headline says the same. The extra prose is commentary, not added claims. It says the bounds make the formula "consistent with itself" and that the halo "cannot be nearly cold". One quibble: the theorem proves a bound, not self-consistency. That doesn't amount to overclaiming.
- **FROM_WILD:** The Result just inverts the definition `deBroglie = 2πħc²/(m·eV·v)` over the hypothesis's two numeric windows. Mass in [1e-22, 1e-20] eV and λ in [0.1, 10] kpc force v = h/(mλ) into roughly [115 m/s, 1.5e6 m/s]. The stated bounds are then loosened to 100 m/s and c/150 for presentation. So it is a restatement of the hypothesis's numbers through its own defining formula. The wild part plays no role: the boson/even-spin condition, "all of dark matter", and quantum wave behaviour on galactic scales are all unused. The output is also unsurprising. The bound "v < c" is already in `World`, and v ≤ c/150 is not a physical result. It only shows that the chosen windows were set up to be non-relativistic. Any particle with this mass and wavelength would give the same bound, whatever its spin or dark-matter fraction.
- **NOVELTY:** The scaling λ = 2πħ/(mv), normalized for ultralight masses and halo velocities, is textbook FDM material. Hui (2021) gives λ_dB = 0.48 kpc (10⁻²² eV/m)(250 km/s/v), and HOTW 2016 states λ ~ 1 kpc for m ~ 1e-22 eV at galactic velocities. Reading this backwards to get a velocity range is the same known relation. Searched: "fuzzy dark matter de Broglie wavelength … Hui Ostriker Tremaine Witten".
- **Verdict:** Not worth keeping. The derivation is a trivial algebraic inversion of the hypothesis's own definition, with nothing physical in it.

Sources:
- [Hui, Ostriker, Tremaine, Witten 2016, arXiv:1610.08297](https://arxiv.org/abs/1610.08297v2)
- [ar5iv version of 1610.08297](https://ar5iv.labs.arxiv.org/html/1610.08297)
- [Hui 2021 review, arXiv:2101.11735](https://arxiv.org/pdf/2101.11735.pdf)
