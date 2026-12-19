# Fuzzy dark matter fixes the speed and the kinetic energy of halo particles

- Hypothesis: #76 Dark matter is a galaxy-sized quantum wave ([file](../../hypotheses/076-dark-matter-is-a-galaxy-sized-quantum-wave.md), [Lean](../../formal/H076.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [076-fuzzy-dark-matter-fixes-the-speed-and-the-kinetic-energy-of-try1.lean](076-fuzzy-dark-matter-fixes-the-speed-and-the-kinetic-energy-of-try1.lean)

## Result
Take a World where all dark matter is a boson with mass between 1e-22 eV and 1e-20 eV, and where its de Broglie wavelength in halos is between 0.1 kpc and 10 kpc. Then the typical halo speed must lie between 100 m/s and 1600 km/s. Also, each particle carries at most 2e-27 eV of kinetic energy, (1/2) m v².

The speed window matches real galaxies and clusters, from dwarf galaxies up to rich clusters. So the hypothesis does not conflict with them. The energy bound means each quantum is extremely cold: about 1e-27 eV, which is around 30 orders of magnitude below the thermal energy of the cosmic microwave background.

## How it follows from the hypothesis
1. Write the de Broglie wavelength as λ = A / (eV · m v), with A = 2π ħ c² and m in eV. Every factor is positive, so the two kpc-scale bounds on λ become two linear bounds on the momentum-like product p = m v: (kpc/10) · eV · p ≤ A, and A ≤ 10 kpc · eV · p.
2. Use 3 < π ≤ 4 and the CODATA values for ħ, c, eV and kpc. This gives 1.15e-18 ≤ p ≤ 1.54e-16 (in eV·m/s).
3. Combine with the mass window. Since 1e-22 · v ≤ m v ≤ 1.54e-16, we get v ≤ 1.54e6 m/s. Since 1.15e-18 ≤ m v ≤ 1e-20 · v, we get v ≥ 115 m/s.
4. Kinetic energy: m v² = p · v ≤ 1.54e-16 · 1.54e6 = 2.37e-10. Dividing by 2c² gives (1/2) m v² / c² ≤ 1.32e-27 eV, which is below 2e-27 eV.

## Why the hypothesis is needed
In the model, the halo speed is a free parameter anywhere in (0, c). A World with v = 1 m/s is allowed and breaks the speed bound. Only the claim pins down v: the ultralight mass window together with a kiloparsec-scale wavelength. A heavy particle, or a wavelength that is not galactic in size, leaves v and the energy per particle unconstrained.

```lean
/-- Kinetic energy per particle, (1/2) m v², expressed in eV
    (with m = massEV · eV / c²). -/
def kineticEV (w : World) : ℝ := w.massEV * w.vHalo ^ 2 / (2 * cLight ^ 2)

/-- Halo speeds lie between 100 m/s and 1600 km/s, and each particle
    carries at most 2e-27 eV of kinetic energy. -/
def Result (w : World) : Prop :=
  (100 ≤ w.vHalo ∧ w.vHalo ≤ 1.6e6) ∧ kineticEV w ≤ 2e-27
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The Lean Result says only two things: 100 ≤ v ≤ 1.6e6 m/s, and m v²/(2c²) ≤ 2e-27 eV. The English goes further. It says the speed window "matches real galaxies and clusters" and that the hypothesis "does not conflict with them." Neither is in Result. Its claim that the energy is "around 30 orders of magnitude below the thermal energy of the CMB" is also wrong. The CMB's kT is about 2.3e-4 eV, so 1e-27 eV is about 23 orders below it, not 30. The title "fixes the speed" overstates a window that spans four orders of magnitude.
- **FROM_WILD:** The result is the hypothesis's number ranges run back through λ = 2πħ/(mv), which is a model definition. A mass window plus a wavelength window bounds v = h/(mλ), and KE = (mv)·v/2. That is arithmetic. It uses nothing from the "wild" content: no wave behaviour at galactic scale, no soliton cores, no suppression of small halos, no bosonic statistics. It is also circular. The literature got the "kpc-scale wavelength" figure by plugging in v ~ 100 km/s, so getting v back out restates an input. The bosonic condition (Even twiceSpin) and fraction = 1 play no part in the derivation. They are decorative. Any particle of any spin with those mass and wavelength values gives the same bounds.
- **NOVELTY:** The relation λ ≈ 1 kpc at m ~ 1e-22 eV, v ~ 100 km/s is the defining scaling in the original fuzzy dark matter paper, and Hui's talk slides give λ ≈ 2 kpc × (10 km/s / v). The speed window is that standard relation inverted. The "extremely cold" energy per particle is a trivial consequence. Earlier sources: Hu, Barkana and Gruzinov (2000) on the Jeans/de Broglie scale.
- **Verdict:** Not worth keeping. It is a unit-conversion exercise built on the model's definition, it adds no physics, and its English overclaims.

Sources:
- [Hui, Ostriker, Tremaine, Witten, arXiv:1610.08297](https://arxiv.org/abs/1610.08297v2)
- [ar5iv HTML version](https://ar5iv.labs.arxiv.org/html/1610.08297)
- [Hui, Moriond 2017 slides](https://indico.in2p3.fr/event/13763/contributions/15238/attachments/12645/15528/2-_Moriond2017v1_LamHui.pdf)
- [Hu, Barkana, Gruzinov 2000, astro-ph/0003365](https://ar5iv.arxiv.org/html/astro-ph/0003365)
