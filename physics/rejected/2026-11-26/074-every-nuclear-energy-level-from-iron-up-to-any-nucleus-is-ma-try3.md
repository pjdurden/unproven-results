# Every nuclear energy level from iron up to any nucleus is matched exactly by some strange quark matter composition

- Hypothesis: #74 Strange matter is the true ground state ([file](../../hypotheses/074-strange-matter-is-the-true-ground-state.md), [Lean](../../formal/H074.lean))
- Date: 2026-11-26
- Status: REJECTED
- Lean: [074-every-nuclear-energy-level-from-iron-up-to-any-nucleus-is-ma-try3.lean](074-every-nuclear-energy-level-from-iron-up-to-any-nucleus-is-ma-try3.lean)

## Result
Assume strange quark matter is the true ground state. Take any bound nucleus (Z, A) and any energy per baryon e with E(⁵⁶Fe) ≤ e ≤ E(Z, A). Then some electrically neutral bulk quark matter composition contains strange quarks (ys > 0) and has energy per baryon exactly e.

So the energy curve of neutral strange matter covers the whole band of nuclear binding energies, from iron up to each nucleus. In particular, every nucleus has a strange quark matter composition that is exactly degenerate with it, a level crossing between nuclear matter and strange matter. Without the hypothesis this fails: quark matter can sit entirely above the nuclear band and never cross any nuclear level.

## How it follows from the hypothesis
1. **Ground state.** The hypothesis plus the already proved `metastable` give a neutral composition g with strangeness ys_g > 0. Its energy E(g) is below every nucleus, and in particular E(g) < E(⁵⁶Fe) ≤ e.
2. **The atom's composition.** The nucleus (Z, A) has a neutral two-flavour composition a (`atom_neutral`). By `atom_stable`, E(a) > E(Z, A) ≥ e.
3. **A path between them.** The neutral constraints are linear equalities and sign conditions, so the neutral set is convex. The straight path p(t) = (1-t)a + t g, for t in [0, 1], therefore stays neutral (`neutral_mix`).
4. **Continuity.** The energy f(t) = quarkE(p(t)) is continuous: it is the assumed continuous `quarkE` composed with an affine map.
5. **Intermediate value theorem.** Since f(1) < e < f(0), there is some t in [0, 1] with f(t) = e.
6. **Strict interior.** t is not 0, because f(0) > e, and t is not 1, because f(1) < e. So the strangeness of p(t), which is t·ys_g, is strictly positive.

## Why the hypothesis is needed
Take the world where every nucleus sits at 930 MeV and every quark matter composition sits at 940 MeV. All the background axioms hold there. Iron is bound and 930 lies in its own band, but no quark matter composition has energy 930, so Result fails. The hypothesis is what puts some quark matter below iron. Two-flavour matter always lies above every atom, so this crossing has to happen in the strange sector.

```lean
/-- For every bound nucleus and every energy between iron and that nucleus, some neutral quark
matter composition containing strange quarks has exactly that energy per baryon. -/
def Result (w : World) : Prop :=
  ∀ Z A, w.bound Z A → ∀ e : ℝ, w.nucE 26 56 ≤ e → e ≤ w.nucE Z A →
    ∃ yu yd ys ye, Neutral yu yd ys ye ∧ 0 < ys ∧ w.quarkE yu yd ys ye = e
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **Match:** The English claim states what `Result` says. For every bound (Z, A) and every e with E(Fe) ≤ e ≤ E(Z, A), there is a neutral composition with ys > 0 and quarkE = e. The extra wording ("level crossing", "covers the band") is commentary and doesn't claim more than the formula. One problem with that commentary: the matching composition is a non-equilibrium mix with different flavour content from the nucleus. So "exactly degenerate with" a nucleus has no physical meaning. Nothing could make that transition, since the strong interaction would have to change flavour and a weak process would have to be fine-tuned.
- **From the wild part:** The hypothesis does one thing in this proof. It supplies a single neutral point g where quarkE(g) < E(Fe). Everything else comes from the modelling setup and standard mathematics:
  - `quarkE_cont` makes the energy continuous over all neutral compositions, including non-β-equilibrium ones. That assumption is itself questionable.
  - The neutral set is convex.
  - `atom_stable` gives an atom's composition with energy above E(Z, A).
  - The intermediate value theorem then gives a point with energy exactly e.
  
  Any continuous function on a connected set that takes a value below iron and a value above the nucleus passes through every energy in between. ys > 0 is automatic once you move off the u,d endpoint toward g. So the Bodmer–Witten content is used only as "some value below E(Fe)". The minimality part of `Hypothesis` (that g is the ground state) is never used. The result is a weaker, generic consequence of the hypothesis plus an artificial continuity axiom, with no physical prediction attached. The "why the hypothesis is needed" counterexample just shows that without a point below iron the IVT has nothing to work with. Not worth keeping.
- **Novelty:** I searched for "strange quark matter energy per baryon degenerate with every nucleus intermediate value composition non-equilibrium strangeness fraction". Nothing in the literature makes this claim. I'd put that down to it being trivial, not to it being new. The results only cover the standard comparison with ⁵⁶Fe (about 930 MeV), finite-size effects and model dependence:
  - [arXiv:1707.06610](https://arxiv.org/abs/1707.06610v2)
  - [PRL 120, 222001](https://doi.org/10.1103/physrevlett.120.222001)
  - [astro-ph/0407155](https://arxiv.org/pdf/astro-ph/0407155)
  - [arXiv:1001.3294](https://arxiv.org/pdf/1001.3294)
  - [hep-ph/0402234](https://arxiv.org/pdf/hep-ph/0402234)
  - [hep-ph/9810529](https://arxiv.org/pdf/hep-ph/9810529)
  - [arXiv:1210.1968](https://arxiv.org/pdf/1210.1968v1)
  - [arXiv:1112.5765](https://arxiv.org/pdf/1112.5765)
