# Fuzzy dark matter forces halo speeds between 100 m/s and 1% of light speed

- Hypothesis: #76 Dark matter is a galaxy-sized quantum wave ([file](../../hypotheses/076-dark-matter-is-a-galaxy-sized-quantum-wave.md), [Lean](../../formal/H076.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [076-fuzzy-dark-matter-forces-halo-speeds-between-100-m-s-and-1-o-try1.lean](076-fuzzy-dark-matter-forces-halo-speeds-between-100-m-s-and-1-o-try1.lean)

## Result
If all of dark matter is a boson with mass between 1e-22 and 1e-20 eV whose de Broglie wavelength in halos is between 0.1 and 10 kpc, then the typical halo particle speed v must satisfy

100 m/s ≤ v ≤ c/100.

So halo dark matter must be non-relativistic, moving at less than 1% of light speed. This is a self-consistency check: the de Broglie formula the claim relies on is only valid in that regime. The claim also puts a floor on v: halos colder than 100 m/s cannot exist in this picture.

## How it follows from the hypothesis
1. Unpack the hypothesis to get 1e-22 ≤ m ≤ 1e-20 (in eV) and kpc/10 ≤ λ ≤ 10 kpc, where λ = 2πħc²/(m·eV·v).
2. The denominator D = m·eV·v is positive, so we can clear it from both wavelength bounds. This gives (kpc/10)·m·eV·v ≤ 2πħc² ≤ 10·kpc·m·eV·v. These say the product m·v is pinned by the wavelength window.
3. Lower bound: m ≤ 1e-20 and v > 0 give m·v ≤ 1e-20·v. Combine this with 2πħc² ≤ 10·kpc·eV·m·v and π > 3. With the CODATA values, this forces v ≥ about 115 m/s, so v ≥ 100 m/s.
4. Upper bound: m ≥ 1e-22 gives 1e-22·v ≤ m·v. Combine this with (kpc/10)·eV·m·v ≤ 2πħc² and π ≤ 4. This forces v ≤ about 1.53e6 m/s, which is below c/100 ≈ 3.0e6 m/s.

## Why the hypothesis is needed
A World only assumes 0 < v < c. A world with v = 1e8 m/s (a third of light speed) and mass 1 eV is allowed, and for it the Result fails. Only the combined mass window and kiloparsec wavelength window of the fuzzy dark matter claim force the speed into the non-relativistic band.

```lean
/-- Halo dark matter moves at between 100 m/s and one percent of light speed. -/
def Result (w : World) : Prop :=
  100 ≤ w.vHalo ∧ w.vHalo ≤ cLight / 100
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match:** The English mostly matches Result. Result proves that any world satisfying the Hypothesis has 100 m/s ≤ v ≤ c/100, and the headline and "halos colder than 100 m/s cannot exist in this picture" say the same thing. The line about the de Broglie formula only being valid when v is non-relativistic is commentary, not part of the claim. One problem: "forces halo speeds" makes this sound like physics, but the bounds come from a wavelength window the modeller picked. The Lean code turns "kpc scale" into 0.1–10 kpc, and any other choice would give different numbers. The bounds are also loose: the actual range is about 115 m/s to 1.5×10⁶ m/s.
- **From the wild part:** No. The Hypothesis fixes the mass m to a window and the wavelength λ = 2πħ/(mv) to a window. Result just solves the defining formula for v, so v = 2πħc²/(m·eV·λ), and plugs in the end points. This uses only the definition in `deBroglie`, positivity and arithmetic. It does not use anything about bosons, the claim that all of dark matter is this particle, soliton cores, or galactic quantum behaviour. The spin and fraction parts of the Hypothesis are never used. It is a rearrangement of the Hypothesis, not a consequence of it. The counterexample world (1 eV, v = c/3) only shows that the windows are doing work, not that the physics is.
- **Novelty:** Known. The scaling ħ/(mv) ≈ 1.92 kpc · (10⁻²² eV/m) · (10 km/s/v) is the standard fuzzy dark matter formula, from Hui, Ostriker, Tremaine and Witten 2017 (eq. 1) and repeated in later work. Inverting it to get v for a given m and λ is routine. It is also well known that fuzzy dark matter halos are non-relativistic, with v of about 10–300 km/s.
- **Verdict:** Not worth keeping. It is a trivial inversion of the definition, and its numbers depend on the chosen window.

Sources:
- [Hui et al., arXiv:1610.08297](https://arxiv.org/abs/1610.08297v2)
- [ar5iv HTML of 1610.08297](https://ar5iv.labs.arxiv.org/html/1610.08297)
- [Dark matters on the scale of galaxies, arXiv:2007.15539](https://arxiv.org/pdf/2007.15539)
- [COZMIC I, arXiv:2410.03635](https://arxiv.org/pdf/2410.03635)
