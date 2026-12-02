# Every stable nucleus is exactly degenerate with some strange quark matter composition

- Hypothesis: #74 Strange matter is the true ground state ([file](../../hypotheses/074-strange-matter-is-the-true-ground-state.md), [Lean](../../formal/H074.lean))
- Date: 2026-12-02
- Status: REJECTED
- Lean: [074-every-stable-nucleus-is-exactly-degenerate-with-some-strange-try1.lean](074-every-stable-nucleus-is-exactly-degenerate-with-some-strange-try1.lean)

## Result
Assume strange quark matter is the true ground state. Then for every bound nucleus (Z, A) there is an electrically neutral bulk quark matter composition that contains a strictly positive number of strange quarks and has exactly the same energy per baryon as that nucleus.

So the strange quark matter landscape has a level crossing with every nucleus in the chart, iron included. Each crossing sits at a nonzero strangeness, between the nucleus's own strangeness-free flavour content and the strange ground state.

## How it follows from the hypothesis
1. Apply the frozen consequence `metastable` to the hypothesis. It gives a neutral composition g = (gu, gd, gs, ge) with gs > 0 whose energy is strictly below every bound nucleus.
2. Fix a bound nucleus (Z, A). By `bound_valid` and `atom_neutral`, its flavour content a = ((A+Z)/A, (2A-Z)/A, 0, Z/A) is a neutral composition with no strange quarks. By `atom_stable`, quark matter with composition a lies strictly above nucE Z A.
3. Take the straight segment s(t) = (1-t)a + t g for t in [0, 1]. Each point is a neutral composition. Nonnegativity holds because both endpoints are nonnegative. Baryon number and charge neutrality are linear identities, so the convex combination keeps them (a `linear_combination` step). The strangeness along the segment is t gs.
4. The energy along the segment, t ↦ quarkE(s(t)), is continuous because `quarkE_cont` is composed with a continuous path.
5. At t = 0 the energy is above nucE Z A (step 2). At t = 1 it is below (step 1). The intermediate value theorem (`intermediate_value_Icc'`) gives some t in [0, 1] where the energy equals nucE Z A exactly.
6. This t cannot be 0, because the energy at t = 0 is strictly above nucE Z A. So t > 0, and the strangeness t gs is strictly positive.

## Why the hypothesis is needed
Without the hypothesis, every neutral quark matter composition can lie above all nuclei. In the world where quark matter costs 940 MeV per baryon for every composition and every nucleus costs 930 MeV, all the World axioms hold. But no quark matter composition is degenerate with ⁵⁶Fe, so Result fails. The crossing only exists because the hypothesis forces some strange composition below iron, while `atom_stable` keeps the strangeness-free atomic composition above it.

```lean
/-- Every bound nucleus is exactly degenerate (same energy per baryon) with some neutral bulk
quark matter composition carrying a strictly positive strangeness. -/
def Result (w : World) : Prop :=
  ∀ Z A, w.bound Z A →
    ∃ yu yd ys ye, Neutral yu yd ys ye ∧ 0 < ys ∧ w.quarkE yu yd ys ye = w.nucE Z A
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: NOT FOUND

NOTES:

**1. MATCH.** The English claims more than `Result` says.
- The title says "every *stable* nucleus". `Result` quantifies over `w.bound`, which in the model can be any nucleus. In `sat`, `bound` holds for every pair with 0 < A and Z ≤ A, so it includes things that are not stable.
- The text also says each crossing "sits … between the nucleus's own strangeness-free flavour content and the strange ground state." `Result` says nothing about where the crossing composition lies. It only asserts that some neutral composition with ys > 0 exists. The segment comes from the proof and is not part of the theorem.
- Calling this a "level crossing" with physical meaning is also extra. The crossing is degeneracy with arbitrary non-equilibrium compositions, which never apply at zero pressure.

**2. FROM_WILD.** The countermodel (`notAlways`) shows the hypothesis is formally needed. But the only thing the proof takes from it is the weak, instantiated consequence "some neutral composition is below ⁵⁶Fe". Everything else comes from the intermediate value theorem plus the modelling choices:
- `quarkE_cont`: continuity of energy as a function over all of ℝ⁴.
- `atom_stable`: the strangeness-free composition is above the nucleus.

Any continuous function that is above a value at one point and below it at another crosses it in between. That is textbook mathematics, not a consequence of strange matter being the ground state. The minimality and β-equilibrium parts of the hypothesis are never used. The physical content is also empty: E/A at a fixed, non-equilibrium flavour composition is not an observable, and "exact degeneracy" with it has no effect on decays, strangelet production or stellar structure. So this is a cosmetic corollary of continuity plus "something is below iron." I'd reject it.

**3. NOVELTY.** I found no paper that states this as a result. One standard search returned only background on Bodmer–Witten and stability windows. The idea is implicit in the standard E/A-versus-strangeness-fraction curves, which drop from above 930 MeV in the two-flavour limit to below it in the three-flavour stability window (Farhi–Jaffe-style analyses; see the stability-window papers below). Anyone looking at those plots sees the crossing. It isn't stated as a theorem because it is trivial.

Sources:
- [Conditions for the existence of stable strange quark matter (arXiv:1612.00755)](https://arxiv.org/pdf/1612.00755)
- [Strange Quark Matter and Compact Stars (astro-ph/0407155)](https://arxiv.org/pdf/astro-ph/0407155)
- [Density dependent quark mass model revisited: stability windows (arXiv:2007.04494)](https://arxiv.org/pdf/2007.04494)
- [From strangelets to strange stars: a unified description (arXiv:1510.04362)](https://arxiv.org/pdf/1510.04362)
- [Strange stars in the Field Correlator Method (arXiv:1104.3352)](https://arxiv.org/pdf/1104.3352)
- [arXiv:1210.1968](https://arxiv.org/pdf/1210.1968v1)
- [Quark matter in compact stars (arXiv:0809.4228)](https://arxiv.org/pdf/0809.4228)
