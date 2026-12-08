# If all dark matter is 1e17 to 1e23 g black holes, Hawking radiation removes less than 1e-8 of it per cosmic age

- Hypothesis: #77 All dark matter is asteroid-mass black holes ([file](../../hypotheses/077-all-dark-matter-is-asteroid-mass-black-holes.md), [Lean](../../formal/H077.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [077-if-all-dark-matter-is-1e17-to-1e23-g-black-holes-hawking-rad-try2.lean](077-if-all-dark-matter-is-1e17-to-1e23-g-black-holes-hawking-rad-try2.lean)

## Result
The Hawking mass-loss rate of a black hole of mass M grams is

|dM/dt| = ħ c⁴ / (15360 π G² M²).

Integrating this rate gives exactly the `lifetime` formula in the model. For each hole, take its fractional loss rate |dM/dt| / M. Weight it by the PBH mass density in that hole's mass bin, then multiply by the present age of the universe. The result is the mass density that the PBH population radiates away in one cosmic age at today's rate:

E = ∫ t_U · |dM/dt|(M) / M d(pbh)(M).

**Result:** E ≤ ρDM / 1e8. Black-hole dark matter loses less than one part in a hundred million of its mass to Hawking radiation per present age of the universe. The worst case is a population sitting entirely at 1e17 g, which loses about 1.7e-9.

Surviving to today does not give this bound. Holes of 1e16 g live about 8e22 s, far longer than the 4.35e17 s age of the universe, so the model's survival axiom allows them. A population of them still loses about 1.7e-6 of its mass per cosmic age, more than 100 times the bound.

## How it follows from the hypothesis
1. The total PBH density is at most ρDM, and the hypothesis puts exactly ρDM in [1e17, 1e23] g. So the PBH measure of everything outside that window is ρDM minus ρDM, which is 0. Almost all PBH mass sits in the window.
2. For any M in the window, t_U · |dM/dt| / M = t_U ħ c⁴ / (15360 π G² M³). This falls as M grows. Using π ≥ 3 and M³ ≥ 1e51, the inequality t_U ħ c⁴ · 1e8 ≤ 15360 · 3 · G² · 1e51 shows the integrand is at most 1e-8. This step is exact rational arithmetic on the constants.
3. The integrand is at most 1e-8 almost everywhere, so the integral is at most 1e-8 times the total PBH density.
4. The total PBH density is at most ρDM, so E ≤ 1e-8 · ρDM = ρDM / 1e8.

## Why the hypothesis is needed
Take a world with ρDM = 1 where all of the dark matter is 1e16 g black holes. Their Hawking lifetime is longer than the age of the universe (shown using π ≥ 3), so the world meets every axiom, including Hawking survival. In this world E = t_U ħ c⁴ / (15360 π G² · 1e48), and π ≤ 4 shows this is above 1e-8. So the Result fails.

The Result comes from the hypothesis's lower edge of 1e17 g. Survival alone only rules out masses below about 1e15 g, which is not enough.

```lean
open MeasureTheory

/-- Hawking mass-loss rate (g s^-1) of a black hole of mass `M` grams,
|dM/dt| = ħ c^4 / (15360 π G^2 M^2); integrating it gives `lifetime`. -/
def massLossRate (M : ℝ) : ℝ :=
  hbar * cLight ^ 4 / (15360 * Real.pi * GNewton ^ 2 * M ^ 2)

/-- Mass density (g cm^-3) radiated away by the PBH population through Hawking
emission during one present age of the universe, at the current rate. -/
def evaporatedDensity (w : World) : ENNReal :=
  ∫⁻ M, ENNReal.ofReal (tUniverse * massLossRate M / M) ∂w.pbh

def Result (w : World) : Prop :=
  evaporatedDensity w ≤ ENNReal.ofReal (w.ρDM / 10 ^ 8)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The body of the English matches Result: E = ∫ t_U·|dM/dt|/M d(pbh) ≤ ρDM/1e8, with the rate frozen at today's value. Two small points. First, the headline says "less than", but Result only proves ≤. Second, "Hawking radiation removes … per cosmic age" means the current rate times t_U, not mass actually lost so far. The body says this, so it is a fair paraphrase.
- **Why it does not rest on the wild part.** The only thing the proof takes from the hypothesis is that all PBH mass sits at M ≥ 1e17 g. Inside the window, the per-hole bound t_U/(3τ(M)) ≤ 1e-8 is just the textbook Hawking formula plus arithmetic on constants. Scaling by ρDM adds nothing, because the bound holds for any population of holes above 1e17 g at any density. The claim that PBHs *are* the dark matter does no work; only the mass cutoff matters.
- **Mostly restating the window's lower edge.** The result amounts to "holes at ≥1e17 g barely evaporate". That is exactly why the asteroid-mass window starts there. The edge is set by evaporation limits (gamma rays, e±), and those limits come from holes of about 1e16–1e17 g still radiating noticeably. The counterexample at 1e16 g shows the 1e17 cutoff is needed. It does not show the hypothesis is doing anything new.
- **Physics caveats.**
  - The model's lifetime formula (5120πG²M³/ħc⁴) is the photon-only approximation. It leaves out greybody factors and the extra species that can be emitted. Literature puts the hole that lives exactly one age of the universe at about 5×10^14 g. That shifts the numbers by O(1) factors without changing the conclusion.
  - The stated loss fraction of about 1.7e-9 at 1e17 g matches t_U/(3τ) with τ ≈ 8e25 s.
- **Already known.** A 1e17 g PBH outliving the universe by a factor of about 10^6–10^7 is standard (Carr et al. review, BlackHawk). This is a units exercise, not a finding.
- **Verdict: not worth keeping.** It is trivial and well known, and its strength comes from the hypothesis's mass bound rather than from the wild claim.

Sources:
- [How open is the asteroid-mass PBH window? (2403.03839)](https://arxiv.org/abs/2403.03839)
- [Hawking radiation from PBHs transiting the solar system (2506.14041)](https://arxiv.org/pdf/2506.14041)
- [Primordial regular black holes as all the dark matter III (2507.02396)](https://arxiv.org/pdf/2507.02396)
- [BlackHawk (2012.12902)](https://arxiv.org/pdf/2012.12902)
- [Corrections to Hawking radiation from asteroid-mass PBHs (2407.09724)](https://arxiv.org/pdf/2407.09724)
- [Ultra-high-energy neutrinos from PBHs (2503.19227)](https://arxiv.org/html/2503.19227v2)
- [Carr et al. review (2006.02838)](https://arxiv.org/abs/2006.02838)
