# The kiloparsec wavelength forces fuzzy dark matter halo speeds to lie between 100 m/s and 2000 km/s

- Hypothesis: #76 Dark matter is a galaxy-sized quantum wave ([file](../../hypotheses/076-dark-matter-is-a-galaxy-sized-quantum-wave.md), [Lean](../../formal/H076.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [076-the-kiloparsec-wavelength-forces-fuzzy-dark-matter-halo-spee-try3.lean](076-the-kiloparsec-wavelength-forces-fuzzy-dark-matter-halo-spee-try3.lean)

## Result

Suppose every part of the claim holds. Dark matter is a boson with mass from 1e-22 to 1e-20 eV, and its de Broglie wavelength in halos is between 0.1 and 10 kpc. Then the typical halo speed of the particles must lie between 100 m/s and 2000 km/s. So the claim fixes the velocity scale of the halos that hold the dark matter, and that scale is the galactic one. The upper end is below c/150. The particles therefore move non-relativistically (Lorentz factor below 1.00003), which shows the non-relativistic de Broglie formula the claim uses is self-consistent. Halos with velocity dispersions outside this window, such as relativistic flows or hot cluster cores faster than 2000 km/s, cannot have kpc-scale wave dark matter in this mass range.

## How it follows from the hypothesis

1. Take the mass window 1e-22 ≤ m ≤ 1e-20 (in eV) and the wavelength window kpc/10 ≤ λ ≤ 10 kpc, where λ = 2πħc²/(m·eV·v).
2. Clear the positive denominator m·eV·v. This gives (kpc/10)·eV·(m v) ≤ 2πħc² and 2πħc² ≤ 10 kpc·eV·(m v).
3. Multiply the mass bounds by v > 0: 1e-22·v ≤ m v ≤ 1e-20·v.
4. Upper speed bound: combine the first inequality with m v ≥ 1e-22·v and π ≤ 4. This gives v ≤ 8ħc²/(kpc/10·1e-22·eV) ≈ 1.53e6 m/s, which is at most 2e6 m/s.
5. Lower speed bound: combine the second inequality with m v ≤ 1e-20·v and π > 3. This gives v ≥ 6ħc²/(10 kpc·1e-20·eV) ≈ 115 m/s, which is at least 100 m/s.
6. Steps 4 and 5 are linear in the quantities v, m·v and π, so linear arithmetic over the exact SI constants finishes the proof.

## Why the hypothesis is needed

The model only requires 0 < v < c. A World with v = 1e8 m/s, an ordinary allowed setting, breaks the Result. What excludes it is the wild part of the claim: the joint requirement of an ultralight mass and a kiloparsec-scale wavelength. If the mass were not pinned near 1e-22 to 1e-20 eV, or the wavelength not pinned to galactic size, nothing would tie v to the galactic range. The converse fails: a speed in the window says nothing about mass, spin or dark matter fraction.

```lean
/-- The typical halo speed of the dark-matter particles lies between
    100 m/s and 2000 km/s (so in particular below c / 150). -/
def Result (w : World) : Prop := 100 ≤ w.vHalo ∧ w.vHalo ≤ 2e6
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The headline says the same thing as `Result`, which is 100 ≤ v ≤ 2e6 m/s. The wording "the kiloparsec wavelength forces" leaves out that the mass window is also needed, but the derivation section says so. The prose adds extra claims: below c/150, a Lorentz factor under 1.00003, the de Broglie formula being "self-consistent", and hot cluster cores ruled out. These follow from the same bound or are commentary, but Lean did not prove them. Treat them as decoration. They do not change the headline.
- **FROM_WILD:** The proof only inverts the model's own definition, λ = 2πħc²/(m·eV·v). If you fix m to [1e-22, 1e-20] eV and λ to [0.1, 10] kpc, v is just the third variable of that equation and lands in the interval it has to. The result is the projection of the hypothesis's own box onto v, so it restates the inputs with a change of units. No physics of the wild part is used. Soliton cores, the suppression of small halos and the quantum-pressure dynamics never appear. The "kpc scale" window (0.1 to 10 kpc) is an arbitrary modelling choice. The velocity window inherits that choice and has no physical content of its own. The "self-consistency" point is circular: v ≪ c is already a precondition for using the non-relativistic formula, and the model assumes it through `vHalo_lt_c`. This is decorative use of the hypothesis.
- **NOVELTY:** The scaling is the standard fuzzy dark matter one. Hui, Ostriker, Tremaine and Witten 2016 write the wavelength as ħ/(mv) ≈ 1.92 kpc × (1e-22 eV/m) × (10 km/s/v); the search confirmed the paper but not this exact formula. Hui's 2021 review gives λ_dB = 2π/(mv) = 0.48 kpc × (1e-22 eV/m) × (250 km/s/v). The core of the field's motivation runs the other way: galactic speeds of about 10 to 250 km/s plus m ≈ 1e-22 eV give a kpc-scale wavelength. Reading that relation backwards for v is textbook, not new. Searched: "fuzzy dark matter de Broglie wavelength 1.92 kpc (10 km/s / v) (1e-22 eV / m) Hui Ostriker Tremaine Witten".
- **Verdict:** Not worth keeping. It is a unit-conversion tautology built from the hypothesis's own numeric windows.

Sources:
- [Hui, Ostriker, Tremaine, Witten 2016, arXiv:1610.08297](https://arxiv.org/abs/1610.08297v2)
- [ar5iv version of 1610.08297](https://ar5iv.arxiv.org/html/1610.08297)
- [Hui 2021 review, arXiv:2101.11735](https://arxiv.org/pdf/2101.11735.pdf)
