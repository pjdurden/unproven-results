# Fuzzy dark matter halos must have speeds between 0.1 km/s and c/150

- Hypothesis: #76 Dark matter is a galaxy-sized quantum wave ([file](../../hypotheses/076-dark-matter-is-a-galaxy-sized-quantum-wave.md), [Lean](../../formal/H076.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [076-fuzzy-dark-matter-halos-must-have-speeds-between-0-1-km-s-an-try1.lean](076-fuzzy-dark-matter-halos-must-have-speeds-between-0-1-km-s-an-try1.lean)

## Result
Take any world where the hypothesis holds: all of dark matter is a boson with mass between 1e-22 and 1e-20 eV, and its de Broglie wavelength in halos is between 0.1 and 10 kpc. Then the typical halo speed v of the particles must satisfy

100 m/s < v < c/150 (about 2000 km/s).

So the particles in the halo must be non-relativistic, with v/c below about 0.7%. This means the non-relativistic de Broglie formula that the hypothesis uses is consistent with itself. It also means the halo cannot be colder than about 0.1 km/s. Neither the mass window nor the wavelength window gives these limits on its own. They come from putting the two windows together.

## How it follows from the hypothesis
1. Write λ = A / D, where A = 2πħc² > 0 and D = m · eV · v > 0. D is positive because m > 0 and v > 0.
2. The wavelength bounds kpc/10 ≤ A/D ≤ 10 kpc become two product inequalities: (kpc/10) · m · eV · v ≤ 2πħc² and 2πħc² ≤ 10 kpc · m · eV · v.
3. Lower speed bound: use π > 3 and m ≤ 1e-20, so m·v ≤ 1e-20·v. Then 6ħc² < 10 kpc · eV · 1e-20 · v. This gives v > 6ħc²/(kpc · eV · 1e-19) ≈ 115 m/s, which is above 100 m/s.
4. Upper speed bound: use π ≤ 4 and m ≥ 1e-22, so 1e-22·v ≤ m·v. Then (kpc/10) · eV · 1e-22 · v ≤ 8ħc². This gives v ≤ 80ħc²/(kpc · eV · 1e-22) ≈ 1.53e6 m/s. Multiplying by 150 gives about 2.3e8 m/s, which is below c ≈ 3.0e8 m/s.
5. Both steps are linear arithmetic in the atoms π, m·v and v, with the SI constants as exact numbers. `nlinarith` closes each one.

## Why the hypothesis is needed
The World structure only requires 0 < v < c. A world with a 1 eV particle moving at v = 1e8 m/s meets every structural condition. But 150 · 1e8 m/s is above c, so the Result fails there (theorem `needs`). The speed bound comes only from combining the ultralight mass window with the kiloparsec wavelength.

```lean
/-- Halo particles are slower than c/150 (non-relativistic) but faster than 100 m/s. -/
def Result (w : World) : Prop :=
  100 < w.vHalo ∧ 150 * w.vHalo < cLight
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** Result says 100 m/s < v and 150·v < c. The English claim says the speed lies between 0.1 km/s and c/150, which is the same statement; c/150 ≈ 2000 km/s is correct. The extra prose is commentary, not part of the claim. The phrase "Neither window alone gives these limits" is true, but only because it is how the result was built.
- **Doesn't come from the wild part.** The Result just turns λ = 2πħ/(mv) around. If m lies in [1e-22, 1e-20] eV and λ lies in [0.1, 10] kpc, then v = 2πħ/(mλ) lies in [2πħ/(m_max·λ_max), 2πħ/(m_min·λ_min)]. That is interval arithmetic on a definition. It does not use the physical content of the hypothesis: no quantum behaviour at galactic scales, no wave dynamics, no solitons, no suppression of small halos. The Boson (`Even twiceSpin`) and `fraction = 1` conditions are never used. The "kpc-scale" window of 0.1 to 10 kpc is a modelling choice the formalizer picked, and the speed bounds just inherit its numbers. Widen it to 0.01 to 100 kpc and the "result" changes by 10× in each direction. So the bounds are an artifact of the modelling, not a prediction.
- **The "self-consistency" claim is circular.** The hypothesis assumes the non-relativistic formula, and a v < c/150 bound derived from that formula does not check it independently. It also says nothing about real halos. Speeds around 10 to 300 km/s are an observational input, and the literature uses them to infer λ, not the other way round.
- **Known.** This is the standard FDM scaling, λ_dB ≈ 0.48 kpc × (10⁻²² eV/m)(250 km/s/v), given in Hui's review and used in HOTW 2016 to motivate kpc wavelengths from v ~ 100 km/s. Reading that relation in reverse is textbook.
- **Search:** "fuzzy dark matter de Broglie wavelength … Hui Ostriker Tremaine Witten" found:
  - [arXiv:1610.08297](https://arxiv.org/abs/1610.08297) (the HOTW paper)
  - [ar5iv HTML version](https://ar5iv.arxiv.org/html/1610.08297)
  - [arXiv:2101.11735](https://arxiv.org/pdf/2101.11735.pdf) (Hui's review, which gives λ_dB = 0.48 kpc (10⁻²² eV/m)(250 km/s/v))
- **Verdict:** discard. It is an arithmetic corollary of a definition plus windows the formalizer chose, and it is not physics that depends on the hypothesis.
