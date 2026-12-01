# A metastable Higgs vacuum forces a non-convex potential and a bubble wall that never settles to a constant speed

- Hypothesis: #52 The vacuum is false and will decay ([file](../../hypotheses/052-the-vacuum-is-false-and-will-decay.md), [Lean](../../formal/H052.lean))
- Date: 2026-12-01
- Status: REJECTED
- Lean: [052-a-metastable-higgs-vacuum-forces-a-non-convex-potential-and-try1.lean](052-a-metastable-higgs-vacuum-forces-a-non-convex-potential-and-try1.lean)

## Result

Take any world that satisfies the hypothesis. Two things follow:

1. **The potential is not convex.** The Standard-Model effective Higgs potential `V` cannot be a convex function of the field. Somewhere between our vacuum and the deeper state, the potential curves the "wrong" way. In other words, a barrier region is unavoidable.
2. **The wall keeps speeding up forever.** The wall of a nucleated true-vacuum bubble never reaches a terminal speed. There is no speed `c` and time `T` such that the wall moves at exactly `c` at every time after `T`.

This is a qualitative statement about what metastability requires. It makes no use of the predicted lifetime of about 10^139 years.

## How it follows from the hypothesis

1. From the hypothesis, take a field value `φ` with `V φ < V v`. This is a lower-energy state.
2. Suppose `V` were convex on all of ℝ. Our vacuum `v` is a local minimum (`v_localMin`). For a convex function, every local minimum is a global minimum (Mathlib's `IsMinOn.of_isLocalMin_of_convex_univ`). That would give `V v ≤ V φ`, which contradicts step 1. So `V` is not convex.
3. From the hypothesis, the wall speed tends to 1 (the speed of light) as `t → ∞`.
4. Suppose the wall speed were eventually equal to some constant `c` for all `t ≥ T`. Then it would also tend to `c`, and since limits are unique, `c = 1`.
5. But the wall is always slower than light (`wall_subluminal`), so its speed at time `T` is below 1. That speed is `c = 1`, which is a contradiction. So the wall never settles to a constant speed.

## Why the hypothesis is needed

Without the hypothesis, the World structure allows a bubble wall moving at a constant speed of 0 at all times. The witness in `needs` is the toy potential with `Γ = 0` and wall speed `fun _ => 0`. It satisfies every field of `World`, but its wall is eventually constant, so `Result` fails.

The non-convexity part also needs the claim's lower-energy state. A convex potential such as `(φ - 1)^2` is consistent with `World` and has no deeper state. Both conclusions come only from the wild content: a deeper vacuum, and walls that approach the speed of light.

```lean
def Result (w : World) : Prop :=
  ¬ ConvexOn ℝ Set.univ w.V ∧ ¬ ∃ c T : ℝ, ∀ t ≥ T, w.wallSpeed t = c
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH fails because the English claims more than Result says.** Result only says two things: `V` is not convex on ℝ, and `wallSpeed` is not eventually constant. The English adds two claims Result does not make:
  - It says "the wall keeps speeding up forever." Result does not say the speed increases, let alone without limit in time. A speed that wobbles up and down while tending to 1 also satisfies Result.
  - It says there is "a barrier region between our vacuum and the deeper state" where the potential "curves the wrong way." Result only says `V` fails to be convex somewhere on ℝ. It says nothing about where, and nothing about a barrier lying between `v` and `φ`.
- **FROM_WILD fails because both parts are standard textbook mathematics with the hypothesis plugged in.**
  - **Non-convexity:** for a convex function, every local minimum is a global minimum. So "`v` is a local minimum (a modelling field) but some `φ` has lower `V`" gives non-convexity immediately, by the contrapositive of a Mathlib lemma. This is just the definition of a false vacuum restated. It adds no physics.
  - **Wall speed:** "f → 1, f < 1 everywhere (a modelling field) ⇒ f is not eventually constant" is a one-line fact about limits. The work is done by the `wall_subluminal` modelling assumption and by the hypothesis's tendsto-1 clause. The 10^139-year lifetime and Γ > 0, which are the actual physics content of the claim, are never used. The "why needed" witness (wall speed ≡ 0) only shows that the field was not assumed. It does not show any physical content.
- **Novelty: both statements are standard.** Coleman–De Luccia (1980) already describe a false vacuum as a local minimum separated from the true vacuum by a barrier, and a bubble that expands "with a speed asymptotically approaching that of light." Non-convexity follows from "local min ≠ global min" by basic convex analysis. The search found no source using the word "non-convex," but the step is too elementary to count as new.
- **Verdict: do not keep.** It is a definitional restatement plus a trivial fact about limits, and the English inflates it.

Sources:
- [Coleman & De Luccia 1980](https://gwern.net/doc/science/physics/astronomy/1980-coleman.pdf)
- [arXiv:1706.06430](https://arxiv.org/pdf/1706.06430)
- [arXiv:1109.4931](https://arxiv.org/pdf/1109.4931)
- [Andreassen–Frost–Schwartz, arXiv:1707.08124](https://arxiv.org/abs/1707.08124)
