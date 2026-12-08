# Asteroid-mass PBH dark matter must glow: Hawking power per gram of dark matter lies between 2e-24 and 4e-6 erg/s

- Hypothesis: #77 All dark matter is asteroid-mass black holes ([file](../../hypotheses/077-all-dark-matter-is-asteroid-mass-black-holes.md), [Lean](../../formal/H077.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [077-asteroid-mass-pbh-dark-matter-must-glow-hawking-power-per-gr-try3.lean](077-asteroid-mass-pbh-dark-matter-must-glow-hawking-power-per-gr-try3.lean)

## Result

Let ρ_DM be the dark-matter density. If the hypothesis holds, the total Hawking power density L emitted by the black holes lies in a band proportional to ρ_DM:

ρ_DM · 2×10⁻²⁴ erg s⁻¹ g⁻¹ ≤ L ≤ ρ_DM · 4×10⁻⁶ erg s⁻¹ g⁻¹.

Here L = ∫ c²|dM/dt| / M d(pbh) is the Hawking luminosity per unit volume. It uses the same photon-only Hawking law that defines `lifetime` in the model, so each gram of black hole emits c²|dM/dt|/M = ħc⁶/(15360 π G² M³).

The lower bound says this kind of dark matter cannot be completely dark. The local dark-matter density is about 7×10⁻²⁵ g cm⁻³, so every cubic centimetre near the Sun would have to emit at least about 1.4×10⁻⁴⁸ erg/s. A halo of 10¹² solar masses would emit between about 4×10²¹ and 8×10³⁹ erg/s. With no black holes, or with black holes making up only a small fraction of the dark matter, there is no lower bound at all.

## How it follows from the hypothesis

1. **Total equals window.** The hypothesis gives pbh([10¹⁷, 10²³]) = ρ_DM, and `pbh_le_DM` gives pbh(ℝ) ≤ ρ_DM. By monotonicity, pbh(ℝ) = ρ_DM.
2. **Nothing lies outside the window.** pbh(window) + pbh(windowᶜ) = pbh(ℝ) = pbh(window), and this value is finite. So pbh(windowᶜ) = 0, which means almost every hole has mass in [10¹⁷, 10²³] g.
3. **Pointwise lower bound.** For M ≤ 10²³ and π ≤ 4, ħc⁶/(15360πG²M³) ≥ 2×10⁻²⁴. This reduces to checking constants.
4. **Pointwise upper bound.** For M ≥ 10¹⁷ and π ≥ 3, the same quantity is ≤ 4×10⁻⁶.
5. **Integrate.** Both bounds hold almost everywhere, so they carry over to the integral by monotonicity. The integral of a constant c is c · pbh(ℝ) = c · ρ_DM, by step 1.

## Why the hypothesis is needed

The lower bound needs all of the claim. Step 1 needs the black holes to make up all of the dark matter, so that the total is an equality rather than an inequality. Steps 2 and 3 need every hole to be no heavier than 10²³ g. If the black holes are only part of the dark matter, the lower bound can fall to zero. In `emptyWorld`, ρ_DM = 1 and there are no black holes, so the Hawking power is 0. That is below 2×10⁻²⁴, so Result fails there.

```lean
open MeasureTheory

/-- Hawking power per gram of black hole (erg s^-1 g^-1) for a hole of mass `M`
grams: c^2 |dM/dt| / M with |dM/dt| = ħ c^4 / (15360 π G^2 M^2), the rate whose
integral gives `lifetime`. -/
def specificPower (M : ℝ) : ℝ :=
  hbar * cLight ^ 6 / (15360 * Real.pi * GNewton ^ 2 * M ^ 3)

/-- Hawking luminosity density (erg s^-1 cm^-3) of the PBH population. -/
def hawkingPower (w : World) : ENNReal :=
  ∫⁻ M, ENNReal.ofReal (specificPower M) ∂w.pbh

def Result (w : World) : Prop :=
  ENNReal.ofReal (w.ρDM * (2 / 10 ^ 24)) ≤ hawkingPower w ∧
  hawkingPower w ≤ ENNReal.ofReal (w.ρDM * (4 / 10 ^ 6))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**MATCH.** The English headline and the "Result" section say the same thing as `Result`: ρ_DM·2e-24 ≤ L ≤ ρ_DM·4e-6, using the photon-only Hawking formula from the model. I checked the constants by hand. specificPower(M) ≈ 3.6e45 / M³ erg s⁻¹ g⁻¹. At M = 1e23 g that is about 3.6e-24, so the 2e-24 lower bound holds. At M = 1e17 g it is about 3.6e-6, so the 4e-6 upper bound holds. The figures for local density and for a 10¹² M☉ halo are just this bound multiplied out, and they check. One small overreach: "photon-only" is a toy coefficient. Real emission in this mass range also includes neutrinos and electrons near 1e17 g (Page/MacGibbon), but `Result` is only about the model's formula.

**FROM_WILD: NO.** The proof is a generic fact about measures, not physics. A finite measure that puts all its mass on [a, b] integrates a decreasing function f to something between f(b)·total and f(a)·total. The hypothesis is used only to say that the support lies in the window and the total is ρ_DM. That is restating the hypothesis, not building on it. The rest is evaluating a known closed-form Hawking rate at the two window edges. `pbh_survive`, the only modelling assumption with physical content, is never used. The "Why the hypothesis is needed" argument (emptyWorld fails) only shows that the hypothesis isn't vacuous. It doesn't show anything new follows from it. The upper bound also adds nothing new: it is just the Hawking rate at 1e17 g, which is the edge of the window by construction.

**NOVELTY: KNOWN.** The standard literature already says that asteroid-mass PBH dark matter must emit Hawking radiation. That emission sets the lower edge of the window: missing gamma/X-ray and 511 keV signals rule out lighter holes, and MeV telescopes are proposed to probe the window. Turning that into "erg/s per gram between f(1e23) and f(1e17)" is a textbook back-of-envelope calculation. The lower bound, about 1e-24 erg/s/g, is many orders of magnitude below anything observable, so it has no empirical content either. I don't think it's worth keeping.

Sources:
- [Ray et al., Near-future MeV telescopes can discover asteroid-mass PBH DM (arXiv:2102.06714)](https://www.arxiv.org/pdf/2102.06714) ([ar5iv](https://ar5iv.labs.arxiv.org/html/2102.06714))
- [arXiv:2402.17823](https://www.arxiv.org/pdf/2402.17823)
- [Primordial black holes review (arXiv:2502.13332)](https://arxiv.org/pdf/2502.13332)
- [Hawking signatures from PBHs transiting the solar system (arXiv:2506.14041)](https://arxiv.org/pdf/2506.14041)
- [arXiv:2604.00515](https://arxiv.org/pdf/2604.00515)
- [arXiv:2605.26204](https://arxiv.org/pdf/2605.26204.pdf)
- [Double-peaked gamma-ray spectra from PBHs (arXiv:2507.16244)](https://arxiv.org/html/2507.16244v1)
- [NSF PAR 10437779](https://par.nsf.gov/servlets/purl/10437779)
