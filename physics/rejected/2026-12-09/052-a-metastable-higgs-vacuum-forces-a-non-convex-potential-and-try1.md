# A metastable Higgs vacuum forces a non-convex potential and a bubble wall that never stops accelerating

- Hypothesis: #52 The vacuum is false and will decay ([file](../../hypotheses/052-the-vacuum-is-false-and-will-decay.md), [Lean](../../formal/H052.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [052-a-metastable-higgs-vacuum-forces-a-non-convex-potential-and-try1.lean](052-a-metastable-higgs-vacuum-forces-a-non-convex-potential-and-try1.lean)

## Result
Take any world where the hypothesis holds. Two things follow:

1. **The potential is not convex.** The Standard Model effective Higgs potential V is not convex over the whole field line. No convex model of the potential can describe a metastable vacuum, however it is tuned.
2. **The wall never stops accelerating.** For every time T after a bubble nucleates, there is a later time t > T at which the wall moves strictly faster than at T. The wall never reaches a terminal speed and never coasts at constant speed from some moment on.

## How it follows from the hypothesis
1. The hypothesis gives a field value φ with V(φ) < V(v). The modelling assumptions give that v is a local minimum of V.
2. From the local minimum we get a radius ε > 0 such that V(v) ≤ V(y) whenever |y − v| < ε.
3. Set d = |φ − v| + 1 and t = min(1/2, ε/(2d)). Then 0 < t ≤ 1/2, and t·d ≤ ε/2. So the point y = (1 − t)v + tφ satisfies |y − v| = t|φ − v| < ε, which puts it inside the ball, so V(v) ≤ V(y).
4. Suppose V were convex. Then V(y) ≤ (1 − t)V(v) + tV(φ). Since t > 0 and V(φ) < V(v), the right side is strictly less than V(v). So V(y) < V(v), which contradicts step 3. Therefore V is not convex.
5. The hypothesis says the wall speed tends to 1 as t → ∞. Causality gives that the wall speed at any fixed time T is below 1. So the open condition "speed > speed(T)" holds near 1, and by the limit it eventually holds for the wall speed.
6. "t > T" also eventually holds. Two eventual properties hold together at some t, which gives the later, strictly faster moment.

## Why the hypothesis is needed
The axioms of a World on their own allow a dull world: a flat potential (which is convex, and whose vacuum is a global minimum), Γ = 0, and a wall speed fixed at 0. In that world the wall never speeds up, so the Result fails. That is the `needs` witness below.

The Result depends on the claim's wild content in two ways:
- **Non-convexity** comes from the claim that a lower-energy state exists. The modelling assumptions only give a local minimum, and a local minimum of a convex function is always a global one.
- **Endless acceleration** comes from the claim that the wall tends to light speed. Combined with strict subluminality, that means the speed can never settle.

```lean
/-- The SM effective potential is not convex, and the true-vacuum bubble wall never
reaches a terminal speed: at every moment there is a later moment where it moves faster. -/
def Result (w : World) : Prop :=
  ¬ ConvexOn ℝ Set.univ w.V ∧
  ∀ T : ℝ, ∃ t : ℝ, T < t ∧ w.wallSpeed T < w.wallSpeed t
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH fails.** The title "a bubble wall that never stops accelerating" and point 2, "The wall never stops accelerating", claim more than `Result` says. `Result` only says that for every T there is some later t with wallSpeed t > wallSpeed T. That allows the wall to slow down over intervals, for example a speed that rises toward 1 while oscillating. It does not give monotone acceleration, and it does not give "accelerating at every moment". The sentence "No convex model of the potential can describe a metastable vacuum, however it is tuned" is also a general meta-claim that is not in `Result`. The part "never coasts at constant speed from some moment on" is correct.
- **FROM_WILD fails.** Both conjuncts follow from basic math, and the wild content does no work:
  - **Non-convexity.** A strict local minimum that is not a global minimum rules out convexity, because a local minimum of a convex function is global. The only part of the hypothesis used is "∃ φ, V φ < V v", which is the definition of "false vacuum". So this conjunct just restates "metastable" as "non-convex".
  - **Wall speed.** If a function tends to 1 and stays strictly below 1, it is never eventually constant, and every value is beaten later on. This is a one-line limit fact. "Tends to c" is put into the hypothesis by hand, and `wall_subluminal` is a modelling axiom.
  - **Unused parts.** Γ > 0, the Γτ⁴ = 1 lifetime, and the 10^138–10^140 window are never used. Those are the actual physics claims of Andreassen–Frost–Schwartz, and they are decorative here. Nothing specific to the Standard Model or the Higgs is used either. Any toy double-well potential gives the same result.
- **NOVELTY: known.** A false vacuum is by definition a non-global local minimum of a double-well (non-convex) potential, as set up in Coleman 1977. Coleman–De Luccia 1980 showed that the nucleated bubble expands with a speed asymptotically approaching that of light, so its wall trajectory is a hyperbola. Without friction the wall keeps speeding up toward c. These are textbook facts.
- **Verdict:** Don't keep this. It turns definitions into a theorem, and the English overstates what was proved.
- **Search:** one standard query, "false vacuum bubble wall asymptotically approaches speed of light Coleman 1977 metastable vacuum non-convex potential".

Sources:
- [Coleman 1980 (Coleman & De Luccia), gwern mirror](https://gwern.net/doc/science/physics/astronomy/1980-coleman.pdf)
- [Coleman tunneling lecture notes (LMU)](https://www2.physik.uni-muenchen.de/lehre/vorlesungen/wise_21_22/Neutrino-Mass-and-Grand-Unification/Material/coleman_tunneling.pdf)
- [False vacuum, Wikipedia](https://www.Wikipedia.com/wiki/False_vacuum)
- [A Step Beyond the Bounce: Bubble Dynamics in Quantum Phase Transitions, arXiv hep-ph/0206053](https://arxiv.org/pdf/hep-ph/0206053)
- [Decay of the false vacuum (Cambridge chapter)](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/378EF9AC5A4BD4B1BD0F3C5EB4850B12/9781009291262c6_71-110.pdf/decay-of-the-false-vacuum.pdf)
