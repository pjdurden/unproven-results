# Strange quark matter with exactly the energy of each nucleus

- Hypothesis: #74 Strange matter is the true ground state ([file](../../hypotheses/074-strange-matter-is-the-true-ground-state.md), [Lean](../../formal/H074.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [074-strange-quark-matter-with-exactly-the-energy-of-each-nucleus-try1.lean](074-strange-quark-matter-with-exactly-the-energy-of-each-nucleus-try1.lean)

## Result
Take any World and any nucleus (Z, A) that exists in it. Then there is a neutral bulk quark matter composition that contains strange quarks (ys > 0) and whose energy per baryon is exactly the nucleus's energy per baryon `nucE Z A`.

So every nucleus, including ⁵⁶Fe, has a strange quark matter partner with exactly the same energy per baryon. The partner lies on the straight line of compositions between the nucleus's own flavour content and the strange ground state. Along that line, partial strangeness conversion crosses the nucleus's energy at an intermediate strangeness, and that composition is the threshold where conversion stops costing energy.

## How it follows from the hypothesis
1. From `Hypothesis`, the theorem `metastable` gives a neutral composition g with ys > 0. Its quark matter energy is strictly below every existing nucleus.
2. Fix an existing nucleus (Z, A). `bound_valid` gives 0 < A and Z ≤ A. `atom_neutral` then shows that the atom's flavour content a is a neutral composition with ys = 0. `atom_stable` shows that quark matter with composition a has energy strictly above `nucE Z A`.
3. Define the segment p(t) = (1-t)·g + t·a. Every point on it is neutral. Nonnegativity holds because both endpoints are nonnegative and the weights are nonnegative. Baryon number 3 and charge neutrality are linear equations, so they hold along the whole segment (a `linear_combination` step).
4. The function t ↦ quarkE(p(t)) is continuous, because `quarkE_cont` composed with an affine map is continuous. At t = 0 it is below `nucE Z A`, and at t = 1 it is above.
5. The intermediate value theorem (`intermediate_value_Icc`) gives some t in [0, 1] where the energy equals `nucE Z A`. Here t ≠ 1, because at t = 1 the energy is strictly larger. So t < 1, and the strangeness (1-t)·ys_g is strictly positive.

## Why the hypothesis is needed
Without the hypothesis, quark matter can sit everywhere above the nuclei. Take the World with `nucE = 930` and `quarkE = 940` everywhere. It satisfies every axiom: iron is minimal, two-flavour matter is above iron, and atoms are stable. But no neutral composition has energy equal to iron's 930, so the Result fails for ⁵⁶Fe. The crossing in step 5 exists only because the hypothesis puts strange matter strictly below the nuclei.

```lean
/-- Every existing nucleus is exactly degenerate in energy per baryon with some neutral
bulk quark matter composition that contains strange quarks. -/
def Result (w : World) : Prop :=
  ∀ Z A, w.bound Z A → ∃ yu yd ys ye, Neutral yu yd ys ye ∧ 0 < ys ∧
    w.quarkE yu yd ys ye = w.nucE Z A
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:

**MATCH.** The "## Result" paragraph matches the Lean `Result` exactly: for every bound (Z, A) there is a neutral composition with ys > 0 whose `quarkE` equals `nucE Z A`. The English then claims more than that:
- It says the partner "lies on the straight line of compositions between the nucleus's own flavour content and the strange ground state". That fact is only inside the proof. `Result` does not say it.
- It calls the crossing "the threshold where conversion stops costing energy". `Result` says nothing about any threshold. IVT gives *some* crossing, not the first one. Even the first crossing isn't a threshold in any physical sense: a fixed-composition bulk state with arbitrary ys has no meaning as a conversion path, because β-equilibrium and rates aren't modelled. The English sells an interpretation the theorem doesn't carry.

**FROM_WILD.** The wild part is used, but the result is weaker than the hypothesis, not a consequence of it:
- Apply `Result` to ⁵⁶Fe. You get a strange neutral composition with `quarkE` = `nucE 26 56`. So strange quark matter *at or below* iron, which is just the Bodmer–Witten inequality with < relaxed to ≤ (and minimality dropped). The theorem is close to a non-strict restatement of the hypothesis.
- The only extra content is IVT applied to `quarkE` along a segment. That comes entirely from the modelling assumption `quarkE_cont` (continuity on all of ℝ⁴, even off-physical compositions) plus the `atom_stable` axiom. This is known mathematics on top of the modelling assumptions.
- Physically, an exact energy degeneracy between a nucleus and some arbitrary non-equilibrium bulk quark composition is an artefact. It has no observable consequence: no rate, no threshold, no signature. Bulk matter at fixed non-equilibrium flavour content with A → ∞ isn't a state anyone could make or detect.
- The "why the hypothesis is needed" counterexample only shows that `Result` isn't a theorem of the bare axioms. It doesn't show that `Result` adds physics beyond "strange matter is at or below iron".

**NOVELTY.** One standard search ("strange quark matter composition energy per baryon equal to nucleus intermediate strangeness threshold conversion Bodmer-Witten") found nothing stating this degeneracy as a result. That's expected, because it is a trivial IVT remark no one would publish. The search did confirm the surrounding background: the 930 MeV iron benchmark, two-flavour matter above it, three-flavour matter below it, and nuclei possibly lowering their energy by converting to strangelets.

**Verdict:** not worth keeping. It is a weakened restatement of the hypothesis plus an IVT artefact, and the English oversells it.

Sources:
- [Strange Quark Matter and Compact Stars (astro-ph/0407155)](https://arxiv.org/pdf/astro-ph/0407155)
- [Quark matter in compact stars (0809.4228)](https://arxiv.org/pdf/0809.4228)
- [A Neutron Star is born (2106.09515)](https://arxiv.org/pdf/2106.09515)
- [Conditions for the existence of stable strange quark matter (1612.00755)](https://arxiv.org/pdf/1612.00755)
- [arXiv 1210.1968](https://arxiv.org/pdf/1210.1968v1)
- [Strange stars in the Field Correlator Method (1104.3352)](https://arxiv.org/pdf/1104.3352)
