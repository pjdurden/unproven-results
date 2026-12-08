# Infinitely many strange quark-matter compositions have exactly the energy per baryon of iron

- Hypothesis: #74 Strange matter is the true ground state ([file](../../hypotheses/074-strange-matter-is-the-true-ground-state.md), [Lean](../../formal/H074.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [074-infinitely-many-strange-quark-matter-compositions-have-exact-try3.lean](074-infinitely-many-strange-quark-matter-compositions-have-exact-try3.lean)

## Result
For bulk neutral quark matter, look at the compositions whose energy per baryon equals that of ⁵⁶Fe exactly. If the hypothesis holds, there are infinitely many of them, and every one of them contains strange quarks (`ys > 0`). So iron does not touch the quark-matter energy landscape at an isolated point. A whole continuum of compositions sits at exactly iron's energy, and each of them has a positive strangeness fraction.

## How it follows from the hypothesis
1. Unpack the hypothesis to get a neutral ground state `G = (a, b, c, d)` with `E(G) < E_Fe`. Then `c > 0`: if `c = 0`, the two-flavour premise would give `E(G) > E_Fe`.
2. For each `u ∈ [1, 3]`, the point `S(u) = (u, 3-u, 0, u-1)` is a neutral two-flavour composition. The premise gives `E(S(u)) > E_Fe`.
3. The neutrality conditions are linear, so the straight segment `P(u,t) = (1-t) S(u) + t G` with `t ∈ [0, 1]` stays neutral (`path_neutral`). Energy along the segment is continuous in `t`.
4. At `t = 0` the energy is above iron, and at `t = 1` it is below. The intermediate value theorem gives some `t ∈ [0, 1]` with `E(P(u,t)) = E_Fe`, and `t < 1` because `E(G) < E_Fe`.
5. Define `φ(p) = (yu - (ys/c) a) / (1 - ys/c)`. On the point `P(u,t)` we have `ys/c = t`, so `φ(P(u,t)) = u`. Every `u` in `[1, 3]` therefore lies in the image under `φ` of the iron-degenerate set.
6. `[1, 3]` is infinite, so the image is infinite, and so is the iron-degenerate set itself.
7. Any iron-degenerate composition has `ys > 0`. If `ys = 0`, the two-flavour premise would put its energy strictly above iron's.

## Why the hypothesis is needed
Take a world where quark matter has the constant energy 940 MeV and every nucleus has 930 MeV. All the background premises hold there. But no composition has iron's energy, so the iron-degenerate set is empty and `Result` fails. The background premises only place quark matter above iron. A composition strictly below iron is what lets continuity force the energy to cross iron's level on every path from the two-flavour line, and that composition is supplied only by the strange-matter hypothesis.

```lean
/-- Neutral bulk quark-matter compositions `(yu, yd, ys, ye)` whose energy per baryon equals
that of ⁵⁶Fe. -/
def ironDegenerate (w : World) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {p | Neutral p.1 p.2.1 p.2.2.1 p.2.2.2 ∧
    w.quarkE p.1 p.2.1 p.2.2.1 p.2.2.2 = w.nucE 26 56}

/-- There are infinitely many neutral quark-matter compositions exactly degenerate with iron,
and every one of them contains strange quarks. -/
def Result (w : World) : Prop :=
  (ironDegenerate w).Infinite ∧ ∀ p ∈ ironDegenerate w, 0 < p.2.2.1
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES: **On MATCH.** The English says there are infinitely many neutral compositions with exactly iron's energy, all with ys > 0. Result says the same: the set is infinite and every point in it has positive strangeness. The extra wording ("not at an isolated point", "continuum") is interpretation, not a stronger claim. Strictly, Result proves only that the set is infinite, not that it forms a continuum, so "continuum" goes slightly beyond what is proved. Still a match.

**On FROM_WILD.** This is a generic intermediate value theorem (IVT) argument, not a consequence of strange-matter physics.
- **What the hypothesis contributes.** It supplies one neutral point G with E(G) < E_Fe. The ground-state minimality in Hypothesis is never used; the proof discards it (`_`).
- **Where the rest comes from.** The background premise `ud_unstable` puts the whole two-flavour line above iron. `quarkE_cont` makes the energy continuous. The neutral set is convex. Given those, any continuous function that is above a level on a segment and below it at one point has an infinite level set. That is the intermediate value theorem plus a one-parameter family of paths.
- **Nothing is special about iron.** The same holds for every level between E(G) and inf E on the two-flavour line. The `ys > 0` half comes only from `ud_unstable`, which is a modelling premise.
- **No physical meaning.** The "iron-degenerate" compositions are arbitrary off-β-equilibrium points in a 2D composition space, so their degeneracy with iron is a level-set artefact. It predicts nothing observable. It is not a phase coexistence, because it is energy per baryon at fixed composition and says nothing about equal pressure or chemical potential. It is not a decay channel either.
- **Why the counterexample doesn't help.** `notAlways` shows the hypothesis is needed, but only as the sign change that IVT requires. That is a trivial, instantiated use.

**Verdict:** not worth keeping.

**On NOVELTY.** One web search, for strange-matter compositions degenerate with iron and the IVT/continuum framing. It found only standard reviews: three-flavour matter lies below two-flavour, E_Fe ≈ 930 MeV, and stability windows in the bag constant. Nothing states this level-set result, presumably because it is trivial and has no physical content.

Sources:
- [Strange Quark Matter and Compact Stars (astro-ph/0407155)](https://arxiv.org/pdf/astro-ph/0407155)
- [Physics and Astrophysics of Strange Quark Matter (astro-ph/9809032)](https://arxiv.org/pdf/astro-ph/9809032)
- [Internal Constitution of Neutron and Strange Stars (astro-ph/9706236)](https://arxiv.org/pdf/astro-ph/9706236)
- [Dense matter in compact stars (1001.3294)](https://arxiv.org/pdf/1001.3294)
