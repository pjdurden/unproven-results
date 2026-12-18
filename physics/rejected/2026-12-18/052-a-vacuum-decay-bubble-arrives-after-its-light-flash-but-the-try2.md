# A vacuum-decay bubble arrives after its light flash, but the warning time becomes a vanishing fraction of the elapsed time

- Hypothesis: #52 The vacuum is false and will decay ([file](../../hypotheses/052-the-vacuum-is-false-and-will-decay.md), [Lean](../../formal/H052.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [052-a-vacuum-decay-bubble-arrives-after-its-light-flash-but-the-try2.lean](052-a-vacuum-decay-bubble-arrives-after-its-light-flash-but-the-try2.lean)

## Result
Take any trajectory `R` of a nucleated true-vacuum bubble wall. It starts at radius `R 0 = 0` and moves with velocity `R'(t) = wallSpeed t`. Then two things hold:

1. **The light flash always arrives first.** For every `t > 0`, `R t < t`. An observer at distance `R t` sees the light from the nucleation event before the wall reaches them. The warning time is `t - R t > 0`.
2. **The warning becomes negligible.** The warning time divided by the elapsed time tends to 0: `(t - R t) / t → 0` as `t → ∞`. Since `R t ≤ t`, the wall's distance `R t` also grows like `t`. So the warning from a bubble that formed far away is a vanishing fraction of its distance.

Together these make "the universe can be deleted without warning" precise. There is always some warning, but for distant bubbles it is asymptotically zero compared with the distance.

## How it follows from the hypothesis
1. **Lag is positive (`lag_pos`).** On `[0, t]` the mean value theorem gives some `c` with `R t / t = wallSpeed c`. Causality says `wallSpeed c < 1`, so `R t < t`.
2. **Late-time growth bound (`growth`).** Suppose `wallSpeed s > a` for all `s ≥ T`. Then the mean value theorem on `[T, t]` gives `R t - R T ≥ a (t - T)`.
3. **Using the wild claim.** The hypothesis says `wallSpeed → 1`. So for any `ε > 0` there is a `T₀` after which `wallSpeed > 1 - ε/2`. Set `T = max T₀ 1`.
4. **Putting it together.** Steps 2 and 3 give `t - R t ≤ (T - R T) + ε t/2 - ε T/2 ≤ C + ε t/2`, where `C = |T - R T|`.
5. **The limit.** For `t > max(T+1, 2C/ε + 1)` we have `2C < ε t`, so `t - R t < ε t`. Step 1 makes the ratio nonnegative, so `|(t - R t)/t| < ε`. This proves `(t - R t)/t → 0`.

## Why the hypothesis is needed
Causality alone (`wallSpeed < 1`) allows walls that stall. Consider a world with `wallSpeed ≡ 0`: no decay (`Γ = 0`) and a flat potential, which is a legitimate `World`. The trajectory `R ≡ 0` satisfies the conditions, and then `(t - R t)/t = 1` for every `t > 0`. The ratio does not tend to 0. So the vanishing-warning conclusion needs the wild claim that the wall accelerates to the speed of light.

```lean
/-- For every true-vacuum bubble wall trajectory `R` (starting at the nucleation point,
with velocity `wallSpeed`), the nucleation light-flash always arrives strictly before the
wall (`R t < t`), yet the warning time `t - R t` is a vanishing fraction of the elapsed time. -/
def Result (w : World) : Prop :=
  ∀ R : ℝ → ℝ, R 0 = 0 → (∀ t, HasDerivAt R (w.wallSpeed t) t) →
    (∀ t, 0 < t → R t < t) ∧
    Filter.Tendsto (fun t => (t - R t) / t) Filter.atTop (nhds 0)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English says what Result says: R t < t for t > 0, and (t − R t)/t → 0. One extra sentence ("R t also grows like t") is an informal gloss and claims nothing beyond the Lean statement.
- **From_wild: no.**
  - Part 1 (R t < t) does not use the hypothesis. It comes from the `wall_subluminal` field of World plus the mean value theorem.
  - Part 2 uses exactly one conjunct of the hypothesis, `Tendsto wallSpeed atTop (nhds 1)`. From R′ → 1 you get R(t)/t → 1, which is standard first-year analysis (a Cesàro / L'Hôpital-type result). The wild parts of the hypothesis are never touched: a lower minimum of V, Γ > 0, and τ ≈ 10^139 yr. The proof would go through just as well in a world with Γ = 0 and a stable vacuum, as long as wallSpeed → 1.
  - The wall reaching light speed is not the wild claim either. It is the textbook Coleman–De Luccia result about bubble kinematics, so the hypothesis is used only for a decorative, non-novel ingredient.
  - The "Why the hypothesis is needed" section is misleading. Its counterexample (wallSpeed ≡ 0) only shows the conclusion needs the wall-speed limit. It says nothing about needing metastability.
- **Novelty: known.** "The bubble expands at nearly c, so it arrives essentially without warning" is the standard picture going back to Coleman & De Luccia (1980). Recent papers discuss the warning time from a light flash ahead of the wall explicitly, including how slowed walls give finite warning. The Lean result is a weak asymptotic version of that kinematic statement.
- **Verdict:** Not worth keeping. It is trivial calculus attached to a non-wild sub-clause.
- **Search:** "Coleman vacuum decay bubble wall approaches speed of light no warning observer".

Sources:
- [Coleman & De Luccia 1980](https://gwern.net/doc/science/physics/astronomy/1980-coleman.pdf)
- [The Signals of Doomsday I (arXiv:2501.15848v4)](https://arxiv.org/html/2501.15848v4)
- [The Signals of the Doomsday (v3)](https://arxiv.org/html/2501.15848v3)
- [arXiv:2209.00639](https://arxiv.org/pdf/2209.00639v1)
