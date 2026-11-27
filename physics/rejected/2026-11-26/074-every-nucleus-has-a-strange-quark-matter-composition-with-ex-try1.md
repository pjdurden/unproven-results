# Every nucleus has a strange quark matter composition with exactly its energy

- Hypothesis: #74 Strange matter is the true ground state ([file](../../hypotheses/074-strange-matter-is-the-true-ground-state.md), [Lean](../../formal/H074.lean))
- Date: 2026-11-26
- Status: REJECTED
- Lean: [074-every-nucleus-has-a-strange-quark-matter-composition-with-ex-try1.lean](074-every-nucleus-has-a-strange-quark-matter-composition-with-ex-try1.lean)

## Result

In any World where the hypothesis holds, take any bound nucleus (Z, A), including ⁵⁶Fe. There is then an electrically neutral bulk quark matter composition that contains strange quarks (ys > 0) and has exactly the same energy per baryon as that nucleus.

So for each nucleus there is a strange quark matter composition with the same energy per baryon. It lies on the straight line in flavour space from the nucleus's own (u, d) flavour content to the strange ground state.

## How it follows from the hypothesis

1. From the hypothesis, the `metastable` consequence gives a neutral ground state g = (g1, g2, g3, g4). It has g3 > 0 and lies strictly below every bound nucleus.
2. For a bound nucleus (Z, A), `atom_neutral` shows that its flavour content a = ((A+Z)/A, (2A−Z)/A, 0, Z/A) is a neutral composition. `atom_stable` shows that its quark matter energy is strictly above `nucE Z A`.
3. Neutrality is preserved along the segment a + t(g − a) for t ∈ [0,1] (lemma `seg_neutral`). The sign conditions are convex combinations of nonnegative numbers. The baryon-number and charge equations are linear, so each is the matching combination (1−t)·(atom equation) + t·(ground-state equation).
4. Along this segment the energy f(t) is continuous, because `quarkE` is jointly continuous and the path is affine. Also f(0) > nucE Z A > f(1). By the intermediate value theorem (`intermediate_value_Icc'`), some t ∈ [0,1] has f(t) = nucE Z A.
5. This t is not 0, because f(0) is strictly above the nucleus energy. So t > 0, and the strangeness of the point is t·g3 > 0.

## Why the hypothesis is needed

Without the hypothesis, quark matter can lie above iron at every composition. For example, take `quarkE ≡ 940` and `nucE ≡ 930`. This World satisfies every axiom, but no composition has energy equal to that of ⁵⁶Fe, so the Result fails. The hypothesis supplies a strange composition below the nucleus. Together with the fact that the nucleus's own flavour content lies above it, this forces the energy to cross the nucleus energy, at a point that contains strange quarks.

```lean
/-- Every bound nucleus has an energy-degenerate neutral strange quark matter partner. -/
def Result (w : World) : Prop :=
  ∀ Z A, w.bound Z A → ∃ yu yd ys ye, Neutral yu yd ys ye ∧ 0 < ys ∧
    w.quarkE yu yd ys ye = w.nucE Z A
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **MATCH:** The headline claim ("every bound nucleus has a neutral composition with ys > 0 and quarkE equal to nucE Z A") matches `Result`. But the English goes further. It says the composition "lies on the straight line in flavour space from the nucleus's own (u, d) flavour content to the strange ground state." `Result` only asserts existence and says nothing about the segment. That detail comes from the proof, not the statement. The English also says "including ⁵⁶Fe", which is harmless. Because the English claims more than `Result`, the answer is NO.
- **FROM_WILD:** This is the intermediate value theorem applied to a modelling axiom. `quarkE_cont` and `atom_stable` put the atom's own flavour point above nucE Z A. The hypothesis is used only to supply one neutral point with energy below ⁵⁶Fe, and therefore below every nucleus via `fe_min`. The ground-state minimality clause is never used. Any World with a single neutral composition below iron would give the same result; strangeness comes free from `ud_unstable`. So the conclusion is the hypothesis's existence claim with continuity applied to it. Physically it means nothing. The "degenerate partner" is an arbitrary point that is not in β-equilibrium, with no dynamical or observational meaning. Bulk matter has no surface or Coulomb terms, and nothing in the model makes the degeneracy mean anything (no transition, no resonance, no observable). The wild content (strange matter below ⁵⁶Fe, metastable nuclei) is already all in `metastable`. This adds a level-crossing that any continuous function would have. It is not worth keeping.
- **NOVELTY:** I searched for "strange quark matter composition energy degenerate with nucleus intermediate value flavor space Bodmer-Witten". It returned standard background on strange quark matter (SQM): the hypothesis is E/A < 930 MeV versus ⁵⁶Fe, and adding strangeness lowers the energy by opening a third Fermi sea. Nothing states this "degenerate partner" claim, almost certainly because it is too trivial to publish rather than because it is new.
  - [arXiv:1210.1968](https://arxiv.org/pdf/1210.1968v1)
  - [arXiv:1612.00755: Conditions for the existence of stable SQM](https://arxiv.org/pdf/1612.00755)
  - [astro-ph/0407155: Strange Quark Matter and Compact Stars](https://arxiv.org/pdf/astro-ph/0407155)
  - [arXiv:1104.3352](https://arxiv.org/pdf/1104.3352)
  - [arXiv:1510.04362](https://arxiv.org/pdf/1510.04362)
  - [arXiv:0809.4228](https://arxiv.org/pdf/0809.4228)
