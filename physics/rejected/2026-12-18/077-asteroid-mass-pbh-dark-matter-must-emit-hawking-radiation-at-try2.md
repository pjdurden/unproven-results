# Asteroid-mass PBH dark matter must emit Hawking radiation at a rate per gram between about 3.6e-24 and 3.6e-6 erg/s

- Hypothesis: #77 All dark matter is asteroid-mass black holes ([file](../../hypotheses/077-all-dark-matter-is-asteroid-mass-black-holes.md), [Lean](../../formal/H077.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [077-asteroid-mass-pbh-dark-matter-must-emit-hawking-radiation-at-try2.lean](077-asteroid-mass-pbh-dark-matter-must-emit-hawking-radiation-at-try2.lean)

## Result
Suppose all of the dark matter is primordial black holes (PBHs) of 1e17 to 1e23 g. Then the dark matter is not completely dark: it must give off Hawking radiation. Its Hawking emissivity is the power radiated per unit volume. That emissivity has a nonzero floor and a ceiling, and both are proportional to the dark-matter density:

ρDM · c²/(3 τ(1e23 g)) ≤ ∫ c²/(3 τ(M)) dρ_PBH(M) ≤ ρDM · c²/(3 τ(1e17 g)).

Here τ is the Hawking lifetime. One hole of mass M has Hawking luminosity Mc²/(3τ(M)), so c²/(3τ(M)) is the luminosity per gram. With the constants in the file, the two bounds are about 3.6e-24 and 3.6e-6 erg g⁻¹ s⁻¹ times ρDM.

## How it follows from the hypothesis
1. `lifetime M = K·M³` with K > 0. So for M > 0 the lifetime is positive and increases with M (`lifetime_pos`, `lifetime_mono`).
2. From step 1, the specific Hawking power c²/(3τ(M)) is positive and decreases as M grows (`sp_pos`, `sp_anti`). On the window [1e17, 1e23] it therefore lies between its values at the two endpoints.
3. The hypothesis says the window holds mass density ρDM. The axiom `pbh_le_DM` caps the total PBH density at ρDM. So the total PBH density is exactly ρDM.
4. The window's mass is finite and equals the total, so its complement has measure zero (`measure_compl`). Weighted by mass, almost every PBH lies in the window.
5. Integrate the endpoint bounds from step 2 almost everywhere (`lintegral_mono_ae`). Then evaluate the constant integrals using step 3 (`lintegral_const`). This gives both inequalities.

## Why the hypothesis is needed
A world with no PBHs (`emptyWorld`) has emissivity 0, which is below the strictly positive floor. So the lower bound fails unless the dark matter really is black holes that are light enough. The upper bound fails in a different world: one whose dark matter is surviving 1e16 g holes, which lie below the window. Each side of the result uses a different part of the hypothesis. "All of the dark matter" gives the floor, and the window's lower edge gives the ceiling.

```lean
open MeasureTheory

/-- Hawking luminosity per gram of a black hole of mass `M`, erg g^-1 s^-1:
`L(M)/M = c^2 / (3 τ(M))`. -/
def specificPower (M : ℝ) : ℝ := cLight ^ 2 / (3 * lifetime M)

/-- Hawking power radiated per unit volume by the PBH population. -/
def emissivity (w : World) : ENNReal :=
  ∫⁻ M, ENNReal.ofReal (specificPower M) ∂w.pbh

/-- The dark matter glows: its Hawking emissivity is bounded below and above by
the dark-matter density times the specific powers at 1e23 g and 1e17 g. -/
def Result (w : World) : Prop :=
  ENNReal.ofReal (specificPower ((10 : ℝ) ^ 23)) * ENNReal.ofReal w.ρDM ≤ emissivity w ∧
  emissivity w ≤ ENNReal.ofReal (specificPower ((10 : ℝ) ^ 17)) * ENNReal.ofReal w.ρDM
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English text says what Result says. I recomputed the numbers from the file's own constants. τ(M) ≈ 8.4e-26·M³ s, so c²/(3τ) is about 3.6e-6 erg g⁻¹ s⁻¹ at 1e17 g and about 3.6e-24 at 1e23 g. Both agree with the claim. Some of the wording goes beyond the theorem, but not enough to count as a mismatch. "The dark matter glows" is interpretation. The lifetime formula with 5120π is the old photon-only estimate; real lifetimes include more particle species and greybody factors, so the rate is wrong by an O(1–10) factor. That is a modelling issue, not a mismatch.
- **Not from the wild part.** The Result does not depend on anything risky in the hypothesis. Mathematically it is just this: if a finite measure is concentrated on [a, b] with total mass ρ, and f is positive and decreasing, then f(b)·ρ ≤ ∫f ≤ f(a)·ρ. The hypothesis is only used to put the measure's support inside the window and set its total mass. All the physics comes from the definitions: "every BH radiates at c²/(3τ(M)) per gram" is written into `specificPower` and `lifetime`. That is Hawking's 1974 result, not something derived from "all DM is PBHs." The upper bound doesn't even need DM to be PBHs, only that the PBH masses are at least 1e17 g. The lower bound is "if DM is black holes, DM radiates like black holes," which restates the hypothesis combined with the model's assumptions. The "Why the hypothesis is needed" section only shows the hypothesis isn't vacuous. It does not show the content is non-trivial. Not worth keeping.
- **Known.** Hawking emission from asteroid-mass PBHs is the standard reason the window has a lower edge near 1e17 g, via gamma-ray, 511 keV and e± constraints (Carr et al. reviews; Coogan, Morrison & Profumo 2021). The windowed emissivity bound is a trivial repackaging of that physics. I ran one search; the results below confirm the window and its Hawking-radiation constraints. They don't give the exact bound values at 1e17 g, but none were needed.
- **Sources:**
  - [arXiv:2102.06714](https://arxiv.org/abs/2102.06714)
  - [arXiv:2010.04797](https://arxiv.org/pdf/2010.04797)
  - [arXiv:1906.05950](https://arxiv.org/pdf/1906.05950v1)
  - [arXiv:2210.01914](https://arxiv.org/pdf/2210.01914)
  - [arXiv:2407.09724](https://arxiv.org/pdf/2407.09724)
  - [arXiv:2605.26204](https://arxiv.org/pdf/2605.26204.pdf)
  - [arXiv:2601.05935](https://www.arxiv.org/pdf/2601.05935)
