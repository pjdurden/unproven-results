# If all dark matter is asteroid-mass black holes, their number density is fixed by the dark-matter density to within a factor of 10^6

- Hypothesis: #77 All dark matter is asteroid-mass black holes ([file](../../hypotheses/077-all-dark-matter-is-asteroid-mass-black-holes.md), [Lean](../../formal/H077.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [077-if-all-dark-matter-is-asteroid-mass-black-holes-their-number-try3.lean](077-if-all-dark-matter-is-asteroid-mass-black-holes-their-number-try3.lean)

## Result
Let n be the number density of primordial black holes, meaning the number of holes per cm³. It is computed as n = ∫ (1/M) dρ_PBH(M). If the hypothesis holds, the dark-matter mass density alone fixes n to within a factor of 10^6:

ρ_DM / 10^23 g ≤ n ≤ ρ_DM / 10^17 g.

For example, take a local dark-matter density of about 7×10⁻²⁵ g cm⁻³. The bounds then put the number of black holes in one cubic astronomical unit between about 2×10⁻⁸ and 2×10⁻². The hypothesis only talks about mass density, not about how many holes there are. Even so, it gives both a minimum and a maximum count.

## How it follows from the hypothesis
1. The hypothesis says the PBH mass in the window S = [10^17, 10^23] g equals ρ_DM, which is finite.
2. The world axiom says the total PBH mass is at most ρ_DM. The PBH mass outside S is the total minus the mass in S, so it is at most ρ_DM − ρ_DM = 0. Counting by mass, almost every hole therefore lies in S. This step needs "all of the dark matter", not just "some PBHs sit in the window".
3. On S, 10⁻²³ ≤ 1/M ≤ 10⁻¹⁷. This holds almost everywhere, so the integral of 1/M is bounded above and below by these constants times the total PBH mass.
4. The total PBH mass is at least the mass in S, which is ρ_DM, and at most ρ_DM by the axiom. So it equals ρ_DM. Putting this into step 3 gives ρ_DM·10⁻²³ ≤ n ≤ ρ_DM·10⁻¹⁷.

## Why the hypothesis is needed
In the world with no PBHs (`emptyWorld`), n = 0. That is below the positive lower bound ρ_DM/10^23. Without the hypothesis, ordinary dark matter can carry all the mass while there are no black holes at all.

Both bounds also fail without the "all" part. PBH mass placed below 10^17 g would push n above the upper bound. If PBHs held only part of the dark matter, or sat above 10^23 g, n would fall under the lower bound.

```lean
open MeasureTheory

/-- Number density of primordial black holes (holes per cm^3): the mass
density spread over individual mass `M`, divided by `M`. -/
def numberDensity (w : World) : ENNReal :=
  ∫⁻ M, ENNReal.ofReal (1 / M) ∂ w.pbh

/-- The number density of black holes lies between ρ_DM / 1e23 g and
ρ_DM / 1e17 g. -/
def Result (w : World) : Prop :=
  ENNReal.ofReal (w.ρDM / 10 ^ 23) ≤ numberDensity w ∧
    numberDensity w ≤ ENNReal.ofReal (w.ρDM / 10 ^ 17)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English headline and its two inequalities agree with `Result`. The step-by-step argument describes how the result follows. There is one overreach. The worked example plugs in the *local* galactic density (~7×10⁻²⁵ g cm⁻³) and counts holes per cubic AU. But `ρDM` in `World` is the *cosmological* density. Treating the local density the same way is an extra step that `Result` does not cover. The arithmetic itself is right: about 2.3×10¹⁵ g per AU³, which gives roughly 2×10⁻⁸ to 2×10⁻² holes. Because the main claim matches, I count it as a match with that caveat.
- **FROM_WILD.**
  - `Result` is a trivial restatement of the hypothesis in different units. If all the mass ρ sits on masses in [a, b], then ∫(1/M) dρ lies between ρ/b and ρ/a. That is just monotonicity of the integral.
  - The physics content ("the dark matter is PBHs") enters only as "the measure is concentrated on an interval with total mass ρ_DM". Nothing about black holes is used.
  - The only physics in the model is Hawking evaporation (`pbh_survive`, `lifetime`, the constants), and the proof of `Result` never touches it. It only appears in building `pointWorld` for satisfiability. It is decorative.
  - The argument for why the hypothesis is needed is real but shallow. Of course n = 0 when there are no PBHs, and a mass window always gives a number window.
  - Physically, a factor-of-10⁶ bound saying "number ≈ mass density / typical mass" is ordinary order-of-magnitude bookkeeping, not a derived prediction.
- **NOVELTY.**
  - n = ρ_DM/M is the standard starting point of every PBH encounter-rate or solar-system-perturbation paper. For example, [Loeb 2024, arXiv:2408.10799](https://arxiv.org/pdf/2408.10799) uses ρ_dm = 7×10⁻²⁵ g cm⁻³ and divides by m₂₀·10²⁰ g to get a local number density.
  - [arXiv:2409.04518](https://arxiv.org/pdf/2409.04518) (PBHs in the solar system) does the same.
  - The window bounds are the standard ones: [arXiv:1906.05950](https://arxiv.org/pdf/1906.05950) and [arXiv:2402.15211](https://arxiv.org/pdf/2402.15211).
  - Search query: "primordial black hole dark matter number density n = ρ_DM / M asteroid mass number in solar system".
- **Verdict:** not worth keeping. The formal check is fine, but `Result` is a unit conversion of the hypothesis, and the evaporation physics in the model plays no part in it.
