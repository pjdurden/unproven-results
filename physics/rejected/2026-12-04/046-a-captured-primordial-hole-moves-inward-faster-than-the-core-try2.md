# A captured primordial hole moves inward faster than the core shrinks and gains mass during the star's life

- Hypothesis: #46 Some stars have black holes in their cores ([file](../../hypotheses/046-some-stars-have-black-holes-in-their-cores.md), [Lean](../../formal/H046.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [046-a-captured-primordial-hole-moves-inward-faster-than-the-core-try2.lean](046-a-captured-primordial-hole-moves-inward-faster-than-the-core-try2.lean)

## Result

Suppose some star captured a primordial black hole at its birth, and at some moment that hole adds to the star's light. Then the star has a hole and a capture time `tc`, with onset ≤ `tc` ≤ birth, such that all five points below hold.

1. **Inward motion.** Between the onset of collapse and `tc`, the hole's distance from the star's centre fell by strictly more than the sum of two amounts:
   - how much the core radius shrank;
   - how much the hole's Schwarzschild radius 2Gm/c² grew.

   So if the core did not grow, the hole must have moved inward relative to the centre.
2. **Mass before the star.** The hole already had positive mass when the star's cloud began to collapse.
3. **No mass loss.** The hole's mass at `tc` is at least its mass at onset.
4. **Strict growth.** At the end of the stellar phase, the hole is strictly heavier than it was at onset.
5. **Final mass.** At the end of the stellar phase, the hole is still lighter than the star.

## How it follows from the hypothesis

1. "Primordial" means the hole formed at or before `tEarly`, and `tEarly` comes strictly before the onset of collapse. So the hole formed strictly before onset.
2. The hole already exists at onset. So "not in the core at onset" can only fail because of where the hole is. At onset, the core radius is therefore at most the hole's distance from the centre plus its Schwarzschild radius.
3. Capture gives a time `tc` between onset and birth when the hole is in the core. At `tc`, the distance plus the Schwarzschild radius is strictly less than the core radius. Subtracting the inequality from step 2 gives point 1.
4. After the hole forms, its mass changes at the rate (1 - eff)·acc. Since eff < 1 and acc ≥ 0, this rate is never negative.
   - The mean value theorem (`monotoneOn_of_deriv_nonneg`) then shows the mass never decreases after formation.
   - By step 1, onset, `tc` and every time in the stellar phase all come after formation. This gives point 3.
   - Point 2 comes from `m_pos`.
5. The hypothesis gives a time `t` in the stellar phase where Lacc = eff·acc·c² > 0. That forces acc(t) > 0, so the growth rate at `t` is strictly positive.
6. Suppose the hole's mass at the end of the stellar phase were no larger than at onset. Since the mass never decreases, it would be constant from onset to the end.
   - Then `t` is a local minimum of the mass. This holds even if `t` is the last moment of the stellar phase.
   - Fermat's theorem (`IsLocalMin.hasDerivAt_eq_zero`) then forces the growth rate at `t` to be zero, which contradicts step 5.
   - This gives point 4.
7. Capture keeps the hole in the core until the end of the stellar phase. The assumption `m_lt` then gives point 5.

## Why the hypothesis is needed

Each part of the hypothesis does real work.

- **Primordial origin** is used twice:
  - It makes "not in the core at onset" a statement about position. A hole that formed after onset would count as "not in the core" at onset simply because it did not exist yet. Point 1 would then say nothing.
  - It puts onset strictly after formation, where the growth law applies. That is what allows the mass at onset to be compared with later masses.
- **Capture at birth** supplies the time `tc` and keeps the hole in the core until the end of the stellar phase.
- **Positive accretion luminosity** gives the strict growth.

The toy world `demoW 0` shows the hypothesis is needed. There a primordial hole is captured at birth, but nothing accretes onto it. Its mass stays at 1 the whole time, so point 4 fails.

```lean
/-- Some star has a hole, captured at a time `tc` between onset and birth, such that:
from onset to `tc` the hole's distance to the centre fell by more than the core shrank
plus the growth of its horizon; the hole had positive mass before collapse and did not
lose mass; it is strictly heavier at the end of the stellar phase than at onset; and it
is still lighter than the star at the end. -/
def Result (w : World) : Prop :=
  ∃ (s : Fin w.D.nS) (b : Fin w.D.nH) (tc : ℝ), tc ∈ Set.Icc (w.D.onset s) (w.D.birth s) ∧
    w.D.coreR s (w.D.onset s) - w.D.coreR s tc +
        2 * w.D.G * (w.D.m b tc - w.D.m b (w.D.onset s)) / w.D.c ^ 2 <
      sep (w.D.pos b (w.D.onset s)) (w.D.centre s (w.D.onset s)) -
        sep (w.D.pos b tc) (w.D.centre s tc) ∧
    0 < w.D.m b (w.D.onset s) ∧
    w.D.m b (w.D.onset s) ≤ w.D.m b tc ∧
    w.D.m b (w.D.onset s) < w.D.m b (w.D.stop s) ∧
    w.D.m b (w.D.stop s) < w.D.M s (w.D.stop s)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English describes the Lean Result accurately. It has the existential witnesses s, b and tc with onset ≤ tc ≤ birth, followed by five conjuncts: (1) the drop in separation is larger than the core shrinkage plus the growth of 2G·Δm/c²; (2) m(onset) > 0; (3) m(onset) ≤ m(tc); (4) m(onset) < m(stop); (5) m(stop) < M(stop). The gloss "if the core did not grow, the hole moved inward" needs conjunct 3 as well, but it is presented as a reading, not as an extra claim. One quibble: the title says the hole "moves inward faster than the core shrinks". Conjunct 1 is about net change over [onset, tc], not about speed. That is loose wording, not an overclaim. I'm treating it as a match, with low confidence.
- **FROM_WILD: NO.** Every conjunct comes from unpacking the definitions or from modelling assumptions:
  - Conjunct 1 restates the definitions. ¬InCore at onset gives one inequality and InCore at tc gives the other. Subtracting them is all there is. "Primordial" only serves to make the hole exist at onset, so `formed ≤ t` holds. That is a bookkeeping guard, not physics.
  - Conjuncts 2–4 come from the `growth` law (dm/dt = (1−ε)·acc ≥ 0) together with `m_pos`. Monotonicity and Fermat's theorem are standard mathematics. The hypothesis contributes only the single fact Lacc(t) > 0, i.e. acc > 0 at one moment. Any accreting hole of any origin in any star would give the same strict growth.
  - Conjunct 5 is the assumption `m_lt` applied at stop, which needs only that the hole stays in the core.
  - The wild content goes unused: an ordinary-looking star that is partly powered by accretion, evolves abnormally and collapses into a sub-solar black hole. `OrdinaryLooking`, the Eddington limit, energy balance and Lacc < L are never used in a meaningful way. What remains is "a captured hole that is accreting gains mass and was outside the core before it was inside", which is close to a tautology.
- **NOVELTY.** That captured PBHs sit in the core and grow by accretion is the starting premise of the Hawking-star papers, not a new consequence. The 2024 follow-up already goes further: it finds that asteroid-mass PBHs can consume stars of 1 M⊙ or more within the age of the Universe, giving a channel to sub-Chandrasekhar black holes and red stragglers. A 2026 MIT-linked study models when such stars are destroyed and when they survive.
- **Verdict: do not keep.** The theorem is correct but holds by construction, and it adds nothing physical beyond the modelling axioms.
- Search: "Hawking stars primordial black hole captured during star formation accretion growth Bellinger Caplan 2023". Sources:
  - [arXiv:2312.07647 (Caplan, Bellinger, Santarelli)](https://arxiv.org/abs/2312.07647v2)
  - [ar5iv version](https://ar5iv.labs.arxiv.org/html/2312.07647)
  - [arXiv:2312.06782 (Bellinger et al.)](https://web3.arxiv.org/pdf/2312.06782)
  - [Springer Ap&SS follow-up](https://link.springer.com/content/pdf/10.1007/s10509-024-04270-1.pdf)
  - [arXiv:2406.17052](https://web3.arxiv.org/abs/2406.17052v1)
  - [ApJ via DOAJ](https://doaj.org/article/301ed4a4306740f2986b31caddbaf27a)
  - [MIT news (2026)](https://physics.mit.edu/news/what-happens-to-a-star-that-captures-a-primordial-black-hole/)
