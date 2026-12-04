# Asteroid-mass PBH dark matter must emit Hawking radiation above a guaranteed minimum

- Hypothesis: #77 All dark matter is asteroid-mass black holes ([file](../../hypotheses/077-all-dark-matter-is-asteroid-mass-black-holes.md), [Lean](../../formal/H077.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [077-asteroid-mass-pbh-dark-matter-must-emit-hawking-radiation-ab-try3.lean](077-asteroid-mass-pbh-dark-matter-must-emit-hawking-radiation-ab-try3.lean)

## Result
Suppose all dark matter is primordial black holes with masses between 10^17 g and 10^23 g. Then the Hawking power that the dark matter emits per unit volume has a nonzero minimum:

  ∫ P(M)/M dμ_PBH ≥ ρ_DM c² / (10^27 t_U).

Here P(M) = M c² / (3 τ(M)) is the Hawking power that matches the model's evaporation lifetime τ(M) ∝ M³. So every gram of dark matter must radiate at least 1/10^27 of its rest energy per age of the universe. That is about 2·10^-24 erg s^-1 g^-1. The figure depends only on ρ_DM and fixed constants, not on how the black holes are spread over masses inside the window. This is a minimum signal that no choice of masses inside the window can avoid.

## How it follows from the hypothesis
1. `lifetime_mono`: for 0 < M ≤ N, τ(M) ≤ τ(N), because τ ∝ M³.
2. `lifetime_le`: 3 τ(10^23 g) ≤ 10^27 t_U. This uses π ≤ 4 and arithmetic on the CGS constants. τ(10^23 g) is about 8·10^43 s.
3. `pointwise`: for every M in [10^17, 10^23] g, P(M)/M = c²/(3τ(M)). Steps 1 and 2 make this at least c²/(10^27 t_U). The power per unit mass falls as M grows, so the heaviest allowed hole gives the minimum.
4. `main`: on the window the integrand is at least that constant. So the integral over the window is at least c²/(10^27 t_U) × μ(window). The hypothesis says μ(window) = ρ_DM, which gives exactly ρ_DM c²/(10^27 t_U). The full emissivity is at least its part over the window, because restricting a measure can only make it smaller.

## Why the hypothesis is needed
The axioms only bound the PBH population from above: it is at most ρ_DM and contains no holes that have already evaporated. They put no lower limit on it. In `emptyWorld` there are no PBHs, so the emissivity is 0 while the right-hand side is positive, and the Result fails. Two parts of the claim do the work:
- "All of the dark matter" turns the window's measure into ρ_DM.
- The window's upper edge, 10^23 g, caps how faint each hole can be.

If either is dropped, the minimum disappears: a small fraction of dark matter, or holes far heavier than 10^23 g, can make the emission as small as you like. The lower edge, 10^17 g, plays no part. That is the reverse of the rejected upper bound on emission.

```lean
open MeasureTheory

/-- Hawking power (erg/s) of a black hole of mass `M` grams, consistent with
`lifetime`: P = M c^2 / (3 * lifetime M). -/
def hawkingPower (M : ℝ) : ℝ := M * cLight ^ 2 / (3 * lifetime M)

/-- Hawking power radiated per unit volume by the PBH population:
integral of P(M)/M against the PBH mass density. -/
def hawkingEmissivity (w : World) : ENNReal :=
  ∫⁻ M, ENNReal.ofReal (hawkingPower M / M) ∂w.pbh

/-- Guaranteed Hawking glow: dark matter radiates at least 1e-27 of its rest
energy per cosmic age. -/
def Result (w : World) : Prop :=
  ENNReal.ofReal (w.ρDM * cLight ^ 2 / (10 ^ 27 * tUniverse)) ≤ hawkingEmissivity w
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English says what `Result` says: ∫ P(M)/M dμ ≥ ρ_DM c²/(10²⁷ t_U), with P defined as M c²/(3τ(M)). The number checks out: c²/(10²⁷ × 4.35×10¹⁷ s) ≈ 2.07×10⁻²⁴ erg s⁻¹ g⁻¹. The "Why the hypothesis is needed" section goes further than the Lean. It says that dropping the upper edge or the "all of DM" part "can make the emission as small as you like", and no theorem shown proves that. This is commentary, not the claimed Result, so it doesn't change the verdict. It is still unproven text.
- **From the wild part.** The proof is one step. On the window, the integrand c²/(3τ(M)) is at least its value at 10²³ g, because τ grows with M as M³ by definition. Integrating gives that constant times μ(window), and the Hypothesis sets μ(window) = ρ_DM. The Hypothesis only supplies the normalisation. All the content comes from the model's own Hawking-lifetime formula, which is textbook physics (Hawking 1974–75; Page 1976), plus a monotonicity bound. Here is the wild idea, stated flatly: "if DM is black holes of mass ≤ M_max, it Hawking-radiates at least as much as black holes of mass M_max would". Nothing non-trivial is derived from it.
- **Physics check.** The "guaranteed minimum" is set by 10²³ g holes. Their Hawking temperature is about 10⁻⁷ K, far below the CMB, so they absorb more than they emit and the bound is physically empty. It also gives about 2×10⁻²⁴ erg/s per gram, which no one could observe. The papers that have a usable Hawking signal are about the low edge of the window (10¹⁶–10¹⁷ g, from gamma-ray and e± limits). That is the edge this Result says "plays no part".
- **Novelty.** Hawking emission from PBH dark matter in this window, and its scaling P ∝ M⁻², are standard. They are the basis of the evaporation limits at the lower edge. See the review [arXiv:2006.02838](https://arxiv.org/abs/2006.02838) (Carr et al.).
  - Search query: "Hawking radiation emission asteroid-mass primordial black hole dark matter 1e17 g lower bound signal".
  - Results: [1906.10113](https://arxiv.org/pdf/1906.10113), [1906.04750](https://arxiv.org/pdf/1906.04750), [2402.17823](https://pdf.arxiv.org/abs/2402.17823), [2503.21005](https://arxiv.org/pdf/2503.21005), [2210.01914](https://arxiv.org/pdf/2210.01914), [2407.09724](https://arxiv.org/pdf/2407.09724).
  - None of them states this specific loose floor, because it is a trivial consequence of the standard formula and not a useful prediction.
- **Verdict:** don't keep it.
