# Asteroid-mass PBH dark matter must glow with Hawking radiation at between 2e-24 and 4e-6 erg per second per gram

- Hypothesis: #77 All dark matter is asteroid-mass black holes ([file](../../hypotheses/077-all-dark-matter-is-asteroid-mass-black-holes.md), [Lean](../../formal/H077.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [077-asteroid-mass-pbh-dark-matter-must-glow-with-hawking-radiati-try2.lean](077-asteroid-mass-pbh-dark-matter-must-glow-with-hawking-radiati-try2.lean)

## Result

In any World where the Hypothesis holds, the total Hawking power given off per unit volume by the dark matter is bounded on both sides by a fixed multiple of the dark-matter density:

2e-24 erg s^-1 g^-1 · ρDM ≤ ∫ (Hawking power per gram of a hole of mass M) d(pbh)(M) ≤ 4e-6 erg s^-1 g^-1 · ρDM.

The power per gram comes from the model's own lifetime law. In the model, τ(M) = 5120πG²M³/(ħc⁴), which is the same as τ = M³/(3A) for a mass-loss law dM/dt = -A/M². So a hole of mass M radiates P = c²A/M² = c²M/(3τ(M)), and each gram of it radiates c²/(3τ(M)).

What this means: under the hypothesis, dark matter cannot be completely dark. Every gram of it has to emit at least 2e-24 erg/s. That floor holds no matter how the mass is spread across the window. It is also capped at 4e-6 erg/s per gram, about a millionth of what a gram of the Sun emits (roughly 2 erg/s).

## How it follows from the hypothesis

1. Scaling. τ(M) is a positive constant times M³, so it increases with M for M > 0 (`life_mono`).
2. Lifetimes at the window edges (numerical bounds, using 3 ≤ π ≤ 4): τ(1e17 g) ≥ 8e25 s (`life_lo`) and τ(1e23 g) ≤ 1.1e44 s (`life_hi`). By step 1, every mass in the window has a lifetime between these two values.
3. Power per gram on the window. With c² = 8.988004e20, a lifetime in [8e25, 1.1e44] s gives c²/(3τ) between 2e-24 and 4e-6 (`sp_lo`, `sp_hi`, combined in `hbounds`).
4. Nothing outside the window. The Hypothesis says pbh(window) = ρDM, and the axiom `pbh_le_DM` says pbh(univ) ≤ ρDM. Since pbh(window) + pbh(windowᶜ) = pbh(univ) and pbh(window) is finite, pbh(windowᶜ) = 0. So almost every hole has a mass inside the window.
5. Lower bound. The power-per-gram function is at least (2e-24)·1_window everywhere. Its integral is therefore at least 2e-24 · pbh(window) = 2e-24 · ρDM.
6. Upper bound. By step 4, the power per gram is almost everywhere at most 4e-6. So the integral is at most 4e-6 · pbh(univ), which is at most 4e-6 · ρDM by `pbh_le_DM`.

## Why the hypothesis is needed

The lower bound uses both parts of the claim: that all of the dark-matter density is in black holes, and that none of them is heavier than 1e23 g. Take the allowed World with ρDM = 1 and no PBHs. Its emissivity is 0, which is below 2e-24, so Result fails there (`needs`). Holes heavier than the window would also break the floor, because the power per gram falls off as M⁻³. The upper bound needs the 1e17 g lower edge. Without it, holes down to the survival threshold of about 4e14 g could radiate far more per gram.

```lean
open MeasureTheory

/-- Hawking power per gram (erg s^-1 g^-1) of a hole of mass `M`: the lifetime law
τ = M^3/(3A) comes from dM/dt = -A/M^2, so P = c^2 A / M^2 = c^2 M / (3 τ). -/
def specificPower (M : ℝ) : ℝ := cLight ^ 2 / (3 * lifetime M)

/-- Hawking power per unit volume (erg s^-1 cm^-3) radiated by the PBH population. -/
def darkEmissivity (w : World) : ENNReal :=
  ∫⁻ M, ENNReal.ofReal (specificPower M) ∂w.pbh

/-- Dark matter glows: its Hawking emissivity lies between 2e-24 and 4e-6 erg/s
per gram of dark matter. -/
def Result (w : World) : Prop :=
  ENNReal.ofReal (2 / 10 ^ 24 * w.ρDM) ≤ darkEmissivity w ∧
    darkEmissivity w ≤ ENNReal.ofReal (4 / 10 ^ 6 * w.ρDM)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English and `Result` say the same thing: 2e-24·ρDM ≤ ∫ c²/(3τ(M)) d(pbh) ≤ 4e-6·ρDM, in erg s⁻¹ per gram of dark matter. The comparison to the Sun is extra commentary, not part of the claim, and it is right (L☉/M☉ ≈ 1.9 erg/s/g).
- **Why it doesn't rest on the wild part.** The result comes from the model's own Hawking lifetime law, τ ∝ M³. Power per gram is c²/(3τ), which falls steadily as M grows. The proof just evaluates that at the window edges, 1e17 g and 1e23 g. The hypothesis does only one thing here: it says all the PBH mass sits in [1e17, 1e23] and adds up to ρDM. That turns "a function bounded on an interval, integrated against a measure supported there" into a sandwich bound. This is a simple calculation inside the model's own assumptions. The bold claim, that this population is *all* of the dark matter, only sets the normalization. You get the same bound per gram of PBH for any population in the window, whatever fraction of the dark matter it makes up.
- **The bound says almost nothing.** It spans about 18 orders of magnitude. The 2e-24 floor comes from 1e23 g holes, whose emission is undetectable. The interesting physics ,  the actual photon/electron spectra and the gamma-ray background limits at the 1e17 g edge ,  is not captured at all. The one physical point ("PBH dark matter isn't perfectly dark, it Hawking-radiates") is textbook, and it's why the window's lower edge sits where it does.
- **Novelty.** Hawking emission from asteroid-mass PBH dark matter, and the limits it sets near 1e16–1e17 g, are standard results. Examples: [Coogan et al., X-/gamma-ray limits (1906.10113)](https://arxiv.org/pdf/1906.10113), [isotropic gamma-ray background bounds (1906.04750)](https://arxiv.org/pdf/1906.04750), [a revisit of those bounds (2112.15463)](https://arxiv.org/pdf/2112.15463), [Planck/CMB constraint (1612.07738)](https://arxiv.org/pdf/1612.07738), [2026 update of the extragalactic gamma-ray background limits (2606.10013)](https://arxiv.org/html/2606.10013), and [a challenge to the semiclassical evaporation picture (2402.17823)](https://arxiv.org/html/2402.17823v1). The search was "Hawking radiation asteroid-mass primordial black hole dark matter emission constraints 1e17 g gamma-ray".
- **Verdict:** not worth keeping.
