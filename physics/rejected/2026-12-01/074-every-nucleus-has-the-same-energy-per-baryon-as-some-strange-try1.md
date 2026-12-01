# Every nucleus has the same energy per baryon as some strange quark matter composition

- Hypothesis: #74 Strange matter is the true ground state ([file](../../hypotheses/074-strange-matter-is-the-true-ground-state.md), [Lean](../../formal/H074.lean))
- Date: 2026-12-01
- Status: REJECTED
- Lean: [074-every-nucleus-has-the-same-energy-per-baryon-as-some-strange-try1.lean](074-every-nucleus-has-the-same-energy-per-baryon-as-some-strange-try1.lean)

## Result
Take any bound nucleus (Z, A). Some electrically neutral bulk quark matter composition contains strange quarks (ys > 0) and has exactly the same energy per baryon as that nucleus.

So the atom has a strange quark matter state at exactly its own energy. To the nucleus, that state is neither uphill nor downhill. The path from the atom's own flavour content to the ground state passes through this state, and the result holds for every nucleus, iron included.

## How it follows from the hypothesis
1. From the hypothesis, through the proven consequence `metastable`, we get a neutral composition p* with ys* > 0 whose energy is strictly below nucE Z A for every bound (Z, A).
2. The nucleus (Z, A) has the flavour content a = ((A+Z)/A, (2A−Z)/A, 0, Z/A), and this content is neutral (`atom_neutral`). The field `atom_stable` says quarkE(a) > nucE Z A.
3. The neutrality conditions are linear equalities and inequalities, so the neutral compositions form a convex set. So every point a + t(p* − a) with t ∈ [0,1] is neutral. Its strange content is t·ys*.
4. The function f(t) = quarkE(a + t(p* − a)) is continuous because `quarkE_cont` composed with an affine map is continuous. Also f(0) > nucE Z A > f(1).
5. By the intermediate value theorem (`intermediate_value_Icc'`), some t ∈ [0,1] has f(t) = nucE Z A. Here t ≠ 0, since f(0) is strictly above that level. So t > 0, and the strange content t·ys* is strictly positive.

## Why the hypothesis is needed
Without it, quark matter can sit uniformly above all nuclei. In the World where quarkE ≡ 940 MeV and nucE ≡ 930 MeV, every field of `World` holds. But no quark composition has energy 930 MeV, so the Result fails for ⁵⁶Fe. Only the hypothesis puts a strange state below iron. Continuity then forces the energy level of every nucleus to be crossed.

```lean
/-- Every bound nucleus is exactly energy-degenerate (per baryon) with some neutral bulk quark
matter composition that contains strange quarks. -/
def Result (w : World) : Prop :=
  ∀ Z A, w.bound Z A →
    ∃ yu yd ys ye, Neutral yu yd ys ye ∧ 0 < ys ∧ w.quarkE yu yd ys ye = w.nucE Z A
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **MATCH.** The headline sentence does match `Result`: for each bound (Z, A) there is a neutral composition with ys > 0 and quarkE = nucE Z A. The English then claims more than that. Its line that "the path from the atom's own flavour content to the ground state passes through this state" is not in `Result`. It describes the straight line the proof happened to build. `Result` says nothing about paths, about the ground state, or about where the degenerate point sits. The line that the state is "neither uphill nor downhill" for the nucleus gives a physical meaning that `Result` does not support. `quarkE` is the energy of bulk quark matter at any composition, with no surface or Coulomb terms. A finite nucleus cannot be degenerate with it in any sense that matters for a transition. This extra claim alone makes the answer NO.
- **FROM_WILD.** The hypothesis is needed in a formal sense: the quarkE ≡ 940 counterexample shows it. In practice it enters only as an endpoint for the intermediate value theorem. The proof has three ingredients:
  - From the hypothesis: some neutral strange composition lies below iron.
  - From the modelling assumption `atom_stable`: the atom's own composition lies above nucE Z A.
  - From the modelling assumption `quarkE_cont`: continuity on the convex neutral set.
  
  Known mathematics then forces an energy level crossing. Most of the real content comes from `atom_stable` and `quarkE_cont`. The wild premise is used at only one point, through `metastable`. The minimality part of the hypothesis, the actual "ground state" claim, is never used. Only "some strange composition is below iron" is needed. The conclusion is weaker than that premise, a level crossing at an unknown off-equilibrium composition, and has no observable effect. It says nothing about strange stars, strangelets or decay rates. So it is a trivial IVT corollary of a weakened form of the hypothesis. It is not a physical consequence of strange matter being the ground state. Verdict: not worth keeping.
- **NOVELTY.** One standard search for degeneracy at intermediate strangeness found nothing stating this result. It found only standard background on Bodmer–Witten: the 930 MeV benchmark, and three-flavour matter lying below two-flavour matter. The statement is probably absent from the literature because it has no physical content, not because it is new.
- **Sources:**
  - [arXiv:1210.1968](https://arxiv.org/pdf/1210.1968v1)
  - [arXiv:1612.00755](https://arxiv.org/pdf/1612.00755)
  - [astro-ph/0407155](https://arxiv.org/pdf/astro-ph/0407155)
  - [arXiv:1104.3352](https://arxiv.org/pdf/1104.3352)
  - [arXiv:1510.04362](https://arxiv.org/pdf/1510.04362)
  - [arXiv:0809.4228](https://arxiv.org/pdf/0809.4228)
  - [arXiv:2007.04494](https://arxiv.org/pdf/2007.04494)
