# Every nucleus has the same energy per baryon as some neutral strange quark matter composition

- Hypothesis: #74 Strange matter is the true ground state ([file](../../hypotheses/074-strange-matter-is-the-true-ground-state.md), [Lean](../../formal/H074.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [074-every-nucleus-has-the-same-energy-per-baryon-as-some-neutral-try1.lean](074-every-nucleus-has-the-same-energy-per-baryon-as-some-neutral-try1.lean)

## Result
Assume strange quark matter is the true ground state. Then for every bound nucleus (Z, A) there is an electrically neutral bulk quark matter composition that contains a strictly positive amount of strangeness and has exactly the nucleus's energy per baryon. So each nucleus, including ⁵⁶Fe, sits at an exact energy crossing with some strange quark matter phase. Along the flavour line from the nucleus's own (u,d) content to the ground state, the energy has to cross the nuclear level, and it crosses it at a point that already contains strange quarks.

## How it follows from the hypothesis
1. From the hypothesis, the derived consequence `metastable` gives a neutral ground state composition `(u1,d1,s1,e1)` with `s1 > 0` and energy strictly below every bound nucleus.
2. A bound nucleus has `0 < A` and `Z ≤ A`, so its own flavour content `(u0,d0,0,e0)` is a neutral composition (`atom_neutral`). By `atom_stable`, its quark matter energy lies strictly above `nucE Z A`.
3. Neutral compositions form a convex set, because the conditions are linear equalities and nonnegativity (`neutral_mix`). So the straight line from the atom's composition (t = 0) to the ground state (t = 1) stays neutral for t in [0,1]. Its strangeness is `t * s1`.
4. `quarkE` is continuous, so the energy along this line is a continuous function of t. At t = 1 it is at most `nucE Z A` (step 1). At t = 0 it is above `nucE Z A` (step 2). The intermediate value theorem gives some t in [0,1] where the energy equals `nucE Z A` exactly.
5. That t cannot be 0, because the energy at t = 0 is strictly larger. So t > 0, and the strangeness `t * s1` is strictly positive.

## Why the hypothesis is needed
Take the world where every quark matter composition has energy 940 MeV and every nucleus has 930 MeV. All the background facts hold in it: iron is minimal, (u,d) matter is above iron, and atoms are stable. But no quark matter composition has iron's energy, so the Result fails. The crossing exists only because the hypothesis puts some neutral strange matter below the nuclear level, while the background facts keep the matching non-strange composition above it.

```lean
/-- Every bound nucleus is exactly energy-degenerate with some neutral bulk quark matter
composition containing strange quarks. -/
def Result (w : World) : Prop :=
  ∀ Z A, w.bound Z A → ∃ yu yd ys ye, Neutral yu yd ys ye ∧ 0 < ys ∧
    w.quarkE yu yd ys ye = w.nucE Z A
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **MATCH:** The English headline says every bound nucleus has the same energy per baryon as some neutral quark-matter composition with ys > 0. That is exactly what `Result` says. The extra wording ("sits at an exact energy crossing", "along the flavour line") explains the proof but adds no new claim.
- **FROM_WILD ,  why NO:** The Result is the intermediate value theorem applied to a continuous function. The proof needs three things:
  - (a) `quarkE_cont`: continuity across composition. This is a modelling assumption added to the World structure, not established physics.
  - (b) `atom_stable`: a background premise.
  - (c) One neutral strange point below `nucE Z A`.

  The hypothesis supplies only (c), and only through "something lies below iron." Its actual content (a ground state minimising energy in β-equilibrium) is never used, so the hypothesis serves only as an endpoint for the theorem. The conclusion also has no physical meaning. A degeneracy with an arbitrary out-of-equilibrium composition, picked out by continuity, is not a state, a transition or an observable. Nuclei cannot convert into it without weak interactions, and being equal in energy predicts nothing. It also adds nothing to `metastable`. "There is something above and something below, so something in between" is the hypothesis plus continuity, restated. The counterexample in the "Why the hypothesis is needed" section only shows the hypothesis is used in some way. It does not show the use is anything more than trivial.
- **NOVELTY:** I ran one search for this crossing result and found nothing. That is likely because the statement is too trivial to publish, not because it is new. The search returned only general Bodmer–Witten background: the ~930 MeV iron benchmark, three-flavour matter lying below two-flavour matter, and how much the stability windows depend on the model. Sources: [arXiv:1612.00755](https://arxiv.org/pdf/1612.00755), [arXiv:astro-ph/0407155](https://arxiv.org/pdf/astro-ph/0407155), [arXiv:1210.1968](https://arxiv.org/pdf/1210.1968v1), [arXiv:1104.3352](https://arxiv.org/pdf/1104.3352), [arXiv:2007.04494](https://arxiv.org/pdf/2007.04494), [arXiv:hep-ph/0211070](https://arxiv.org/pdf/hep-ph/0211070).
- **Verdict:** Don't keep it. It is a mathematical artefact of the continuity assumption, not physics that follows from the hypothesis.
