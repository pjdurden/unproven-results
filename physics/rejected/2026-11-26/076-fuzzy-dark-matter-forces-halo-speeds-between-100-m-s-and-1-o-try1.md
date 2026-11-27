# Fuzzy dark matter forces halo speeds between 100 m/s and 1% of light speed

- Hypothesis: #76 Dark matter is a galaxy-sized quantum wave ([file](../../hypotheses/076-dark-matter-is-a-galaxy-sized-quantum-wave.md), [Lean](../../formal/H076.lean))
- Date: 2026-11-26
- Status: REJECTED
- Lean: [076-fuzzy-dark-matter-forces-halo-speeds-between-100-m-s-and-1-o-try1.lean](076-fuzzy-dark-matter-forces-halo-speeds-between-100-m-s-and-1-o-try1.lean)

## Result
In any world where the hypothesis holds, the typical speed v of dark-matter particles in galactic halos lies in a fixed window:

100 m/s ≤ v ≤ c/100.

So halo dark matter has to be non-relativistic, moving at under 1% of the speed of light. It also cannot be almost at rest: it must move at more than 100 m/s. The world model only assumes 0 < v < c. The window comes from combining the mass range with the kiloparsec wavelength.

## How it follows from the hypothesis
1. The hypothesis says the de Broglie wavelength λ = 2πħc²/(m·eV·v) lies between kpc/10 and 10 kpc. The mass m lies between 1e-22 and 1e-20 eV.
2. The denominator m·eV·v is positive, so both wavelength bounds can be cleared of the division:
   - (kpc/10)·m·eV·v ≤ 2πħc²
   - 2πħc² ≤ 10·kpc·m·eV·v
3. Lower speed bound: in the second inequality, use m·v ≤ 1e-20·v and π > 3. This gives 6ħc² < 10·kpc·eV·1e-20·v, so v > 6ħc²/(1e-19·kpc·eV) ≈ 115 m/s, which is at least 100 m/s.
4. Upper speed bound: in the first inequality, use 1e-22·v ≤ m·v and π ≤ 4. This gives (kpc/10)·eV·1e-22·v ≤ 8ħc², so v ≤ about 1.53e6 m/s. That is below c/100 ≈ 3.0e6 m/s.
5. With the SI values of ħ, c, eV and kpc filled in, both steps are linear in v and m·v, and linear arithmetic finishes them.

## Why the hypothesis is needed
The model only requires 0 < v < c. Take a world with v = 1 m/s, mass 1 eV and fraction 1. It satisfies every field constraint, but 100 ≤ v fails there, so the Result fails. The speed window holds only because the mass range and the kiloparsec wavelength are imposed together. Nothing else in the model restricts v beyond being below c.

```lean
/-- Halo dark matter moves at least 100 m/s and at most 1% of light speed. -/
def Result (w : World) : Prop :=
  100 ≤ w.vHalo ∧ w.vHalo ≤ cLight / 100
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** Result says exactly 100 ≤ v ≤ c/100, and the headline says the same. One small slip: the body says "more than 100 m/s", but Result proves "at least 100". The window [100 m/s, c/100] is weaker than the bounds actually derived (about 115 m/s to 1.5e6 m/s), so the English does not claim more than Result does.
- **From wild: no.** The Result just turns λ = 2πħ/(mv) around into v = 2πħ/(mλ). It plugs in two boxes the formalisation chose itself: m in [1e-22, 1e-20] eV and λ in [0.1, 10] kpc. Nothing here depends on the physical content of the hypothesis:
  - Being a boson (`Even twiceSpin`) is never used.
  - `fraction = 1` is never used.
  - No wave dynamics, soliton cores or suppressed structure appear.
  - The bounds of 100 m/s and c/100 come entirely from the arbitrary factor-of-10 "kpc scale" window. Make the window 0.01–100 kpc and the bounds move with it.
  - It is also backwards physically. In FDM, v is the observed halo velocity dispersion (about 100–250 km/s, known from kinematics), and λ is *derived* from it. Here an input is "deduced" from a modelling choice about the output, so this is a restatement of the definition of `deBroglie` plus the numeric ranges.
  - Any particle of any spin with this mass and wavelength would give the same speed window.
  - The final answer is also only an order-of-magnitude statement that halo DM is non-relativistic, which is already known from galaxy kinematics.
- **Novelty: known.** The standard FDM scaling λ ≈ 1.19 kpc · (1e-22 eV/m) · (100 km/s / v) is quoted throughout the literature, starting with Hui et al. 2016 (arXiv:1610.08297). Inverting it is textbook.
- **Verdict:** don't keep it. It is an algebraic restatement driven by the chosen windows, and it does not depend on the wild claim.
- **Search:** "fuzzy dark matter de Broglie wavelength 1e-22 eV 100 km/s kpc". Sources:
  - [Hui et al. 2016, arXiv:1610.08297](https://arxiv.org/abs/1610.08297v2)
  - [Hui 2021 review, arXiv:2101.11735](https://arxiv.org/pdf/2101.11735.pdf)
  - [Cusp-core in dSphs, arXiv:2201.01056](https://arxiv.org/pdf/2201.01056)
  - [Iršič et al., Lyman-α FDM constraints, arXiv:1703.04683](https://arxiv.org/pdf/1703.04683)
