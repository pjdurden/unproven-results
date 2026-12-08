# Every nucleus has an energy-degenerate strange quark matter twin

- Hypothesis: #74 Strange matter is the true ground state ([file](../../hypotheses/074-strange-matter-is-the-true-ground-state.md), [Lean](../../formal/H074.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [074-every-nucleus-has-an-energy-degenerate-strange-quark-matter-try1.lean](074-every-nucleus-has-an-energy-degenerate-strange-quark-matter-try1.lean)

## Result
Suppose the Bodmer–Witten hypothesis holds. Then for every bound nucleus (Z, A) there is an electrically neutral bulk quark-matter composition that contains strange quarks (ys > 0) and has exactly the same energy per baryon as that nucleus. So between nuclear matter and the strange ground state there is a critical strangeness at which conversion releases no energy at all. The ground state lies strictly below every nucleus, and the flavour-preserving deconfined state lies strictly above it. Continuity then pushes every nucleus's energy exactly onto the strange-matter energy surface.

## How it follows from the hypothesis
1. A convex mixture of two neutral compositions is neutral (`neutral_mix`). The constraints are non-negativity plus two linear equations, and both survive mixing with weights `1-t` and `t` for t in [0,1].
2. The hypothesis gives the frozen consequence `metastable`. There is a neutral ground state `p0` with `ys > 0` and energy strictly below every nucleus. Every atom also lies strictly below its own flavour-preserving deconfined composition `p1` (ys = 0), which is neutral by `atom_neutral`.
3. Let `f(t)` be the quark energy along the segment `(1-t) p0 + t p1`. It is continuous because `quarkE` is continuous. Also `f(0) < nucE Z A < f(1)`.
4. The intermediate value theorem (`intermediate_value_Icc`) gives some t in [0,1] with `f(t) = nucE Z A`. We cannot have t = 1, because `f(1)` is strictly above the nucleus's energy, so t < 1.
5. At that t the composition is neutral by step 1, and its strangeness `(1-t) ys0` is strictly positive. This is the degenerate strange twin (`crossing`, then `main`).

## Why the hypothesis is needed
Some background world has no strange composition below iron. In the world where `quarkE` is constantly 940 MeV and every nucleus sits at 930 MeV, all the background fields hold. But no quark-matter composition has the energy of any nucleus, so Result fails (`needs`). The crossing exists only because the hypothesis puts a strange state below iron while the frozen assumptions keep the non-strange states above it.

```lean
/-- Every bound nucleus is exactly energy-degenerate with some neutral bulk quark matter
composition containing strange quarks. -/
def Result (w : World) : Prop :=
  ∀ Z A, w.bound Z A → ∃ yu yd ys ye, Neutral yu yd ys ye ∧ 0 < ys ∧
    w.quarkE yu yd ys ye = w.nucE Z A
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **Match.** The Lean `Result` only says this: for each bound nucleus there is some neutral composition with ys > 0 that has the same energy per baryon. The English claims more than that.
  - It says "conversion releases no energy at all". That is a physical statement. A frozen point picked by the intermediate value theorem (IVT), with an arbitrary, non-β-equilibrium flavour mix, has nothing to do with a conversion process. Turning a nucleus into that composition still needs weak flavour changes, and no dynamics is modelled.
  - It also says there is "a critical strangeness", in the singular, "between nuclear matter and the strange ground state". `Result` asserts no uniqueness, no ordering and no path. It is a bare existence claim with no stated link to the ground state or to the nucleus's own composition, and the segment only appears in the proof.
  - "Pushes every nucleus's energy exactly onto the strange-matter energy surface" is rhetoric.
  - Under the "if unsure, NO" rule, the extra physical meaning in the English makes this NO.
- **From the wild part.** The hypothesis is needed only in a thin sense: it supplies one neutral strange point below iron. Everything else comes from modelling assumptions plus the IVT.
  - `atom_stable` (a field put in by hand) gives the point above. Continuity of `quarkE` and convexity of the neutrality constraints then hand over the crossing.
  - The real content of Bodmer–Witten (that point is the global minimum and the true ground state) is not used. Any neutral strange composition below 930 MeV would do, so the minimiser clause is decorative.
  - The output is not a physics result. With a continuous energy function, a degenerate composition exists, but it is non-equilibrium, unobservable and has no consequence. It is a level-set statement: the IVT applied to a toy energy surface.
  - `needs` only shows that a world with nothing below iron has no crossing, which is close to a tautology.
  - A hostile referee would not keep this.
- **Novelty.** One web search turned up the standard Bodmer–Witten stability criteria: two-flavour quark matter must lie above 930 MeV and three-flavour matter below it. It found no "degenerate strange twin" or "critical strangeness" result. That absence most likely reflects triviality, not novelty. Sources: https://arxiv.org/pdf/1612.00755 , https://arxiv.org/pdf/astro-ph/0407155 , https://arxiv.org/pdf/1510.04362 , https://arxiv.org/pdf/0809.4228 , https://arxiv.org/pdf/2007.04494 , https://arxiv.org/pdf/1104.3352
- **Verdict.** Discard.
