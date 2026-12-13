# A black hole that predates a star's parent cloud ends the star's life heavier than it started, but still lighter than the star

- Hypothesis: #46 Some stars have black holes in their cores ([file](../../hypotheses/046-some-stars-have-black-holes-in-their-cores.md), [Lean](../../formal/H046.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [046-a-black-hole-that-predates-a-star-s-parent-cloud-ends-the-st-try2.lean](046-a-black-hole-that-predates-a-star-s-parent-cloud-ends-the-st-try2.lean)

## Result
In some star, there is a black hole that already had positive mass when the star's parent cloud began to collapse. It is strictly heavier when the star's life ends than it was at that onset, and at the end it is still lighter than the star:

0 < m(onset) < m(stop) < M(stop).

So the star's life leaves a mark that cannot be removed: a hole older than the star gained mass, and the hole sitting in the star at death is a real remnant that the star still outweighs.

## How it follows from the hypothesis
1. **Primordial gives a hole at onset.** The hole formed by tEarly, and tEarly comes before the onset of collapse. So `m_pos` gives the hole positive mass at onset. Because formed < onset, the whole span [onset, stop] lies in the open interval (formed, ∞), where the `growth` law holds.
2. **The hole never loses mass.** On (formed, ∞), the hole's mass has derivative (1 − eff)·acc. This is at least 0 because eff < 1 and acc ≥ 0. Mathlib's derivative test (`monotoneOn_of_deriv_nonneg`) then shows m is monotone there. So m(onset) ≤ m(stop).
3. **Positive accretion power means the hole is growing at that moment.** The hypothesis gives a time t in the star's life with 0 < L_acc = eff·acc·c². Since eff and acc are both nonnegative, acc must be positive. Then the growth rate (1 − eff)·acc at t is also positive.
4. **The growth is strict.** Suppose m(onset) = m(stop). Monotonicity then forces m to be constant on [onset, stop]. Inside that interval, the constant function has derivative 0 at t. But `growth` gives derivative (1 − eff)·acc > 0 at t. The interval has unique derivatives (`uniqueDiffOn_Icc`), so these two values would have to be equal, which is impossible. Hence m(onset) < m(stop).
5. **The hole stays lighter than the star.** Capture at birth keeps the hole in the core all the way to `stop`. So the `m_lt` assumption applies at `stop` and gives m(stop) < M(stop).

## Why the hypothesis is needed
`needs` uses the world `demoW 0`. Every modelling assumption holds there, but the hole never accretes, so its mass stays at 1 the whole time and m(onset) < m(stop) fails.

Each wild ingredient does real work in the proof:
- **Primordial** makes the hole exist, with positive mass, before the star begins to form. Without it, a hole formed later would have no defined mass at onset and no growth law there.
- **Capture lasting the whole stellar phase** is what puts the hole in the core at `stop`, so the bound m(stop) < M(stop) applies.
- **Positive accretion power** is what turns "never shrinks" into "strictly grew".

```lean
/-- Some star ends its life holding a black hole that already had positive mass when the
star's parent cloud began to collapse, that is strictly heavier at the end than it was at
that onset, and that is still lighter than the star at the end. -/
def Result (w : World) : Prop :=
  ∃ (s : Fin w.D.nS) (b : Fin w.D.nH),
    0 < w.D.m b (w.D.onset s) ∧
      w.D.m b (w.D.onset s) < w.D.m b (w.D.stop s) ∧
        w.D.m b (w.D.stop s) < w.D.M s (w.D.stop s)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
**1. MATCH fails.**
- **"Predates the parent cloud."** The English says the hole predates the star's parent cloud. Result only says `0 < m b (onset s)`. Nothing in `World` limits `m` before `formed b`, because `m_pos` only applies when `formed b ≤ t`. So a hole that forms later can still have positive "mass" at onset, and Result does not say the hole existed then.
- **"Holding" the hole at death.** The Result docstring says the star "ends its life holding a black hole", and the English says "the hole sitting in the star at death is a real remnant." Result has no `InCore` clause at `stop`. It only compares two numbers, m(stop) < M(stop), and does not say where the hole is.
- **Extra claims.** "Leaves a mark that cannot be removed" and "real remnant" are extra rhetoric with nothing behind them in Result.
- **Missing theorem.** The section on why the hypothesis is needed cites a theorem called `needs`. No such theorem is given. Only `notAlways` appears, which shows the Hypothesis can fail, not that Result does.

**2. FROM_WILD fails.** Result is just the modelling axioms applied once:
- `growth` with eff < 1 and acc ≥ 0 gives "the hole never loses mass."
- Lacc > 0 at one time forces acc > 0, which gives strict growth. That is "accretion means growth," which the `growth` axiom builds in.
- `m_lt` gives m(stop) < M(stop) directly.

None of the wild content of the hypothesis is used:
- **OrdinaryLooking** is never used. That is the part that says the star "looks ordinary while being eaten."
- **Lacc < L** is never used.
- **Primordial** only serves to place `formed` before `onset` so that `m_pos` and `growth` apply. Any hole that formed before onset would do the same job.
- **CapturedAtBirth** only supplies InCore at `stop` so that `m_lt` applies. The "outside at onset, captured during collapse" part does no work.

So the result reduces to "a hole that accretes gains mass and is lighter than its host," which holds for any black hole sitting in a star. It does not depend on the Hawking-star hypothesis.

**3. NOVELTY: known.** Hawking-star models by Bellinger et al. (2023) and Caplan et al. (2023) evolve the central black hole's mass upward by accretion until it either barely changes or consumes the star. The follow-up paper (arXiv:2406.17052) does the same, with sub-solar black holes as the end product. Monotone growth of an accreting hole that stays lighter than its host is built into those models.

**Verdict: discard.**

Sources:
- [Caplan, Bellinger, Santarelli, arXiv:2312.07647](https://arxiv.org/abs/2312.07647v2)
- [Bellinger et al., arXiv:2312.06782](https://web3.arxiv.org/pdf/2312.06782)
- [Sub-Chandrasekhar BHs via Hawking stars, arXiv:2406.17052](https://arxiv.org/html/2406.17052v2)
- [Hawking star – Wikipedia](https://Www.Wikipedia.org/wiki/Hawking_star)
