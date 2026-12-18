# Fuzzy dark matter particles in halos carry kinetic energy below 2e-27 eV

- Hypothesis: #76 Dark matter is a galaxy-sized quantum wave ([file](../../hypotheses/076-dark-matter-is-a-galaxy-sized-quantum-wave.md), [Lean](../../formal/H076.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [076-fuzzy-dark-matter-particles-in-halos-carry-kinetic-energy-be-try1.lean](076-fuzzy-dark-matter-particles-in-halos-carry-kinetic-energy-be-try1.lean)

## Result
If all dark matter is a boson of mass 1e-22 to 1e-20 eV whose halo de Broglie wavelength is 0.1 to 10 kpc, then each particle's non-relativistic kinetic energy ½mv² in a galactic halo is below 2 × 10⁻²⁷ eV. That is about 10⁻²³ K in temperature units, roughly twenty orders of magnitude below the ambient photon temperature.

## How it follows from the hypothesis
1. The hypothesis gives λ = 2πħc²/(m·eV·v) ≥ kpc/10. Clearing the positive denominator gives (kpc/10)·eV·(m v) ≤ 2πħc².
2. With π ≤ 4, the momentum-like product satisfies m v ≤ 1.54 × 10⁻¹⁶ (eV·m/s). This is linear in the monomial m v.
3. Squaring gives (m v)² ≤ 2.3716 × 10⁻³².
4. The ultralight lower bound m ≥ 10⁻²² eV turns this into m v² = (m v)²/m ≤ 2.3716 × 10⁻¹⁰. This is the step where a small mass forces a large speed but a still tiny energy. It is argued by contradiction using 10⁻²²·(m v²) ≤ m·(m v²).
5. Dividing by 2c² gives ½ m v²/c² < 2 × 10⁻²⁷ eV.

## Why the hypothesis is needed
The kinetic energy is not bounded for a generic World. A 1 eV particle moving at 100 km/s carries about 0.056 eV, which violates the Result. The bound comes only from combining the kiloparsec wavelength with the ultralight mass window.

```lean
/-- Non-relativistic kinetic energy per particle, ½ m v², in eV. -/
def kineticEV (w : World) : ℝ :=
  w.massEV * w.vHalo ^ 2 / (2 * cLight ^ 2)

def Result (w : World) : Prop := kineticEV w < 2e-27
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The headline claim, ½mv² < 2×10⁻²⁷ eV, does match `Result`. The English adds things `Result` doesn't contain, though. It converts the bound to a temperature (about 10⁻²³ K) and compares it with "ambient photon temperature," and neither is in the formal statement. The comparison is also wrong: 2×10⁻²⁷ eV divided by k_B is about 2×10⁻²³ K, and the CMB is 2.7 K. That gap is about 23 orders of magnitude, not "roughly twenty." Strictly read, the English claims more than `Result` says, and part of the extra is inaccurate.
- **FROM_WILD.** The bound is just arithmetic on the definitions. The model defines λ = 2πħ/(mv), so KE = ½mv² = (2πħ)²/(2mλ²). Bounding m from below (≥10⁻²² eV) and λ from below (≥0.1 kpc) bounds KE from above. That is substituting numbers into a formula the model built in, not something that rests on "quantum mechanics rules at galactic sizes." The boson condition (`Even twiceSpin`) and "all of dark matter" (`fraction = 1`) are never used. The upper ends of the mass and wavelength ranges aren't needed either. The physics is also trivial: a 10⁻²² eV particle at 100–250 km/s has KE of about 10⁻²⁹ eV, which is just "cold, non-relativistic ultralight dark matter." The "why the hypothesis is needed" argument (a 1 eV particle breaks the bound) only shows that the mass window matters. It does not show that any physical content is involved.
- **NOVELTY.** The standard fuzzy dark matter scaling, λ ≈ 0.48 kpc·(10⁻²² eV/m)(250 km/s/v), is given in Hui et al. 2016 and in reviews. The kinetic energy is ½mv² from that same input, so it adds nothing. The search found no source that states the kinetic-energy bound itself, but it is an immediate consequence of the known scaling. My own check: the maximum allowed mv is about 1.2×10⁻¹⁶ eV·m/s, giving KE ≈ 8×10⁻²⁸ eV, so the 2×10⁻²⁷ eV bound holds. It is still only a loose restatement of the inputs.
- **Verdict:** not worth keeping.

Sources:
- [Hui, Ostriker, Tremaine, Witten 2016 (arXiv:1610.08297)](https://arxiv.org/pdf/1610.08297v1)
- [Ultralight fuzzy dark matter review (arXiv:2507.00705)](https://arxiv.org/pdf/2507.00705)
- [arXiv:2101.11735](https://arxiv.org/pdf/2101.11735.pdf)
- [Granular Structure and Local de Broglie Wavelength in FDM Halos (arXiv:2609.21135)](https://arxiv.org/pdf/2609.21135)
