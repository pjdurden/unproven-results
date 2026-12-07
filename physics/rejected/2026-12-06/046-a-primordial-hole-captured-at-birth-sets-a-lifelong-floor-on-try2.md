# A primordial hole captured at birth sets a lifelong floor on its host star's mass and core radius

- Hypothesis: #46 Some stars have black holes in their cores ([file](../../hypotheses/046-some-stars-have-black-holes-in-their-cores.md), [Lean](../../formal/H046.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [046-a-primordial-hole-captured-at-birth-sets-a-lifelong-floor-on-try2.lean](046-a-primordial-hole-captured-at-birth-sets-a-lifelong-floor-on-try2.lean)

## Result
Assume some star captured a primordial black hole at birth (the Hypothesis). Let μ be the hole's mass at the moment the star's parent cloud began to collapse. Then there is a star and a hole with these properties:

- The hole formed before the collapse of every star's cloud.
- μ > 0.
- At every moment of the star's stellar phase:
  - the hole's mass is at least μ;
  - the star's total mass is greater than μ;
  - the star's core radius is greater than 2Gμ/c², the Schwarzschild radius of the seed.

So the star can never lose enough mass to fall to the seed's mass, and its core can never shrink inside the horizon the seed already had when the cloud started to collapse.

## How it follows from the hypothesis
1. **The hole is older than every star.** Primordial means `formed b ≤ tEarly`. The model also has `tEarly < onset s'` for every star s'. So `formed b < onset s'` for all s'. In particular the hole existed and had positive mass `μ = m b (onset s)` when this star's cloud began to collapse (`m_pos`).
2. **The hole never shrinks after it forms.** For every x > `formed b`, the growth law gives the derivative of the hole's mass as `(1 - eff)·acc`. This is ≥ 0 because `eff < 1` and `acc ≥ 0`. By the mean value theorem (`monotoneOn_of_hasDerivWithinAt_nonneg` on `Ioi (formed b)`), the mass is monotone on `(formed b, ∞)`. That interval contains the onset and the whole stellar phase. So `μ ≤ m b t` for every t in [birth, stop].
3. **The hole sits in the core for the star's entire life.** Capture at birth gives a time tc ≤ birth such that the hole is in the core on [tc, stop]. That interval contains all of [birth, stop].
4. **Mass floor.** At each such t, the in-core axiom `m_lt` gives `m b t < M s t`. Combined with step 2, this gives `μ < M s t`.
5. **Core-radius floor.** At each such t, being in the core means `sep + 2G m(t)/c² < coreR`. Since `sep ≥ 0` (it is a square root), and `2G/c² > 0` with `μ ≤ m(t)`, we get `2Gμ/c² ≤ 2G m(t)/c² < coreR s t`.

## Why the hypothesis is needed
Without the Hypothesis, the World axioms give no positive lower bound on a star's mass or core radius over its life. Positivity holds at each instant, but nothing is assumed about continuity. In `needs` we build a valid World that contains no black holes at all. There, Result fails outright.

Each wild ingredient does its own job:
- **Primordial origin** is what makes the hole exist, with positive mass and monotone growth, already at the onset of collapse. That is what gives μ its meaning as a mass fixed before the star exists.
- **Capture at birth** is what keeps the hole in the core for the whole stellar phase, not just from some later capture time on. So the floor covers the star's entire life, from birth onward.

A hole that wandered into the core later in the star's life would give these bounds only from that later time on.

```lean
/-- Some star hosts a hole that predates every star's collapse, and for the whole stellar phase
the star's mass and core radius stay above the hole's mass at the onset of collapse and the
corresponding Schwarzschild radius; the hole itself never drops below that seed mass. -/
def Result (w : World) : Prop :=
  ∃ (s : Fin w.D.nS) (b : Fin w.D.nH), (∀ s', w.D.formed b < w.D.onset s') ∧
    0 < w.D.m b (w.D.onset s) ∧
    ∀ t ∈ Set.Icc (w.D.birth s) (w.D.stop s),
      w.D.m b (w.D.onset s) ≤ w.D.m b t ∧ w.D.m b (w.D.onset s) < w.D.M s t ∧
      2 * w.D.G * w.D.m b (w.D.onset s) / w.D.c ^ 2 < w.D.coreR s t
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English matches Result clause by clause. It claims the hole formed before every star's onset of collapse, that μ = m(onset) > 0, and that for every t in [birth, stop]: μ ≤ m(t), μ < M(t), and 2Gμ/c² < coreR(t). The closing line ("the star can never lose enough mass to fall to the seed's mass...") only restates those inequalities. The `needs` model mentioned in the English isn't shown here, but that doesn't affect the match.
- **Why FROM_WILD is NO.** Result comes from modelling assumptions and definitions. The wild part of the hypothesis is used only as bookkeeping.
  - "Formed before every onset" is just `formed ≤ tEarly` combined with the axiom `early` (tEarly < onset). That is a modelling fact, not physics.
  - μ > 0 comes from `m_pos`. μ ≤ m(t) comes from `growth`, `eff_lt` and `acc_nonneg`, which make hole mass monotone. That is an axiom: holes don't shrink, since there is no Hawking evaporation in the model.
  - μ < M(t) is the axiom `m_lt` ("a hole in the core is lighter than the star") chained with monotonicity.
  - 2Gμ/c² < coreR(t) is the definition of `InCore` (horizon inside the core) chained with monotonicity.
  - "Captured at birth" adds only one thing: the in-core window starts at or before birth. That is a choice of time interval, not physics.
  - The hypothesis's actual claim ,  an ordinary-looking star partly powered by accretion (`OrdinaryLooking`, 0 < Lacc < L) ,  is never used. Any hole that sits in the core from birth onward would give the same result, whether or not it accretes and whether or not the star looks ordinary.
  - Overall, Result says "a non-shrinking hole that stays in the core is lighter than the star and has a horizon smaller than the core." That restates `m_lt` and `InCore`.
- **Physics value.** Very little. Nobody doubts that a star outweighs a seed hole in its core or that the core is larger than the seed's horizon. For the asteroid-to-sublunar-mass holes actually considered (seed masses ~10⁻¹¹ M☉ in Santarelli et al.), these bounds are many orders of magnitude from binding. The real open questions are capture rates, how accretion feedback works, and the anomalous evolution (red stragglers, sub-Chandrasekhar-mass black holes). None of these is touched.
- **Novelty.** One web search ("Hawking stars primordial black hole captured star formation…"). The scenario is well studied: Bellinger, Caplan et al. modelled the Sun with a central black hole, other work treats capture during cloud collapse, and Gottlieb et al. study accretion and feedback. A seed hole lighter than its host star with a horizon inside the core is assumed throughout that work rather than stated as a finding. I didn't find this exact statement as a theorem anywhere, but it's trivial background, so I've marked it KNOWN.
- **Verdict:** not worth keeping.

Sources:
- [arXiv:2312.06782 – Solar evolution models with a central black hole](https://arxiv.org/html/2312.06782v1)
- [arXiv:2406.17052 – Sub-Chandrasekhar BHs and red stragglers via Hawking stars](https://arxiv.org/html/2406.17052v2)
- [MIT Physics – what happens to a star that captures a primordial black hole](https://physics.mit.edu/news/what-happens-to-a-star-that-captures-a-primordial-black-hole/)
- [ApJ (Jan 2024), DOAJ](https://doaj.org/article/301ed4a4306740f2986b31caddbaf27a)
- [arXiv:2205.13003](https://arxiv.org/abs/2205.13003v1)
