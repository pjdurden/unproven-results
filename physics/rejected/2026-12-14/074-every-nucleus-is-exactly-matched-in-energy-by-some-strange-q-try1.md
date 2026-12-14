# Every nucleus is exactly matched in energy by some strange quark matter

- Hypothesis: #74 Strange matter is the true ground state ([file](../../hypotheses/074-strange-matter-is-the-true-ground-state.md), [Lean](../../formal/H074.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [074-every-nucleus-is-exactly-matched-in-energy-by-some-strange-q-try1.lean](074-every-nucleus-is-exactly-matched-in-energy-by-some-strange-q-try1.lean)

## Result
Assume the Bodmer–Witten hypothesis. Take any bound nucleus (Z, A). Then some electrically neutral bulk quark-matter composition has a strictly positive strange-quark content and an energy per baryon exactly equal to that nucleus's energy per baryon.

Reading it physically: between the nucleus's own flavour content (no strangeness) and the strange ground state there is a critical strangeness. At that strangeness, quark matter is exactly degenerate with the nucleus. Below it, the nucleus wins. Above it, deconfined strange matter wins. This holds for every nucleus, including ⁵⁶Fe.

## How it follows from the hypothesis
1. The hypothesis gives a neutral ground-state composition g whose energy is strictly below that of ⁵⁶Fe. Its strangeness is strictly positive. If it were zero, then by `ud_unstable` the energy of g would lie above iron, which is a contradiction.
2. For a bound nucleus (Z, A), the iron-minimum field `fe_min` shows that g also lies strictly below nucE Z A.
3. The atom's own flavour composition a is neutral (`atom_neutral`), has zero strangeness, and by `atom_stable` its energy lies strictly above nucE Z A.
4. Neutral compositions form a convex set because all the constraints are linear and nonnegative. So the segment (1-t)a + t g for t in [0,1] stays neutral (`neutral_comb`).
5. Energy along this segment is a continuous function of t, because `quarkE` is continuous. It starts above nucE Z A at t=0 and ends below it at t=1. The intermediate value theorem (`intermediate_value_Icc'`) gives a t where it equals nucE Z A exactly.
6. That t is not 0, because at t=0 the energy is strictly above nucE Z A. So t > 0, and the strangeness t·g_s is strictly positive.

## Why the hypothesis is needed
Take the world where quark matter has constant energy 940 MeV and every nucleus has 930 MeV. It satisfies every field of `World`. But no quark-matter composition has energy 930, so no composition is degenerate with ⁵⁶Fe and Result fails. Without the hypothesis, nothing pushes strange matter below the nuclear energy, so there is no crossing to find.

```lean
def Result (w : World) : Prop :=
  ∀ Z A, w.bound Z A → ∃ yu yd ys ye, Neutral yu yd ys ye ∧ 0 < ys ∧
    w.quarkE yu yd ys ye = w.nucE Z A
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOTNOVELTY: KNOWN

Correction, exact format:

MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The "## Result" paragraph matches the Lean statement: for every bound (Z, A) there is some neutral composition with ys > 0 and quarkE equal to nucE Z A. The "Reading it physically" paragraph claims more than that. It says there is *a* critical strangeness with "below it, the nucleus wins; above it, deconfined strange matter wins." That claims a single threshold and a sign change that is monotone in strangeness. Result proves neither. It gives only the existence of one point where the two energies are equal, on one particular segment. quarkE could cross nucE many times, and points with higher ys elsewhere could lie above nucE. Since the English claims more than Result, MATCH is NO.
- **FROM_WILD.** The result is the intermediate value theorem applied to a convex set. Its two endpoints come from (a) the `atom_stable` modelling field, which puts the point above, and (b) the hypothesis, which puts the point below. Only a weak form of the hypothesis is used: "some neutral composition lies below ⁵⁶Fe." The minimiser and ground-state parts are not used. The statement has no physical content. A composition with fixed flavour that is not in β-equilibrium and happens to have the same energy per baryon as a nucleus is not a state, a phase boundary, or a transition point. Nothing physical is degenerate there, because the two systems have different conserved flavour numbers. Any continuous function that is above a value at one point and below it at another crosses it, so this is a decorative corollary of IVT. The `notAlways` countermodel only shows that the hypothesis is needed to have a point below, which is trivial.
- **NOVELTY.** The physics behind it is textbook. E/A of strange quark matter as a function of the strangeness fraction f_s is a smooth curve with a minimum near f_s ≈ 0.7, compared against 930 MeV. So in the Bodmer–Witten window it necessarily crosses the iron line at some intermediate f_s. Standard plots of E/A against f_s show this crossing implicitly (e.g. Schaffner-Bielich et al., "Physics of Strange Matter"; MIT bag versus Color Dielectric Model stability studies; analyses at fixed f_s that are not in β-equilibrium). The search found no paper that states it as a "result," because it isn't one.
- **Verdict:** Not worth keeping.

Searches: "strange quark matter energy per baryon versus strangeness fraction crossing iron 930 MeV non-equilibrium composition".

Sources:
- [Physics of Strange Matter (nucl-th/9801062)](https://arxiv.org/pdf/nucl-th/9801062)
- [Stability of strange quark matter: MIT bag versus Color Dielectric Model (hep-ph/0110091)](https://arxiv.org/pdf/hep-ph/0110091)
- [hep-ph/0209184 (strangeness fraction at fixed f_s, no β-equilibrium)](https://arxiv.org/abs/hep-ph/0209184)
- [Strange quark matter with effective quark masses (hep-ph/9701335)](https://arxiv.org/pdf/hep-ph/9701335)
