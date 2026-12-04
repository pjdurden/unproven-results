# Retrocausal dependence reaches back to an event that is earlier than both measurements in every inertial frame

- Hypothesis: #3 Retrocausality ([file](../../hypotheses/003-retrocausality.md), [Lean](../../formal/H003.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [003-retrocausal-dependence-reaches-back-to-an-event-that-is-earl-try2.lean](003-retrocausal-dependence-reaches-back-to-an-event-that-is-earl-try2.lean)

## Result
In every World where the hypothesis holds, the following is true. Changing the setting on one wing, with the other wing's setting held fixed, changes the law of the hidden state for a non-null set of pasts. The event where that hidden state sits is strictly earlier than both measurement events in every inertial frame. This includes the frame-time `t − v·x` for every subluminal velocity `v` (`|v| < 1`).

So the influence runs from a setting chosen at one wing back to an event at `hiddenAt`. In every frame, that event lies in the common past of both wings, including the far wing, which is spacelike separated from the near one. This is Price's "zigzag" path from one wing back to a shared source and forward to the other wing. Its backward leg is backward in time absolutely: no change of inertial frame turns it into an ordinary forward-in-time influence. The measurement events are spacelike separated, so their order is frame-dependent. The order between the hidden state and the setting that affects it is not.

## How it follows from the hypothesis
1. **Cauchy–Schwarz in 3D (`dot_lt`).** Lagrange's identity gives `(v·d)² ≤ |v|²|d|²`. Suppose `|d|² ≤ T²`, `T > 0` and `|v|² < 1`. Then `|v|²|d|² ≤ |v|²T² < T²`, so `(v·d)² < T²`, and because `T > 0` this gives `v·d < T`.
2. **Causal precedence is frame-invariant (`later_every_frame`).** Suppose `p` precedes `q`. In the frame with velocity `v`, the time difference is `(q.t − p.t) − v·(q − p)_space`. Step 1, with `T = q.t − p.t` and `d` the spatial separation, shows this difference is positive.
3. **Main theorem.** The hypothesis gives one of two cases. Either a change in A's setting changes the hidden law on a non-null set of pasts (with B's setting fixed), or the same holds with the wings swapped. In either case, the frozen fields `hidden_before_A` and `hidden_before_B` combined with step 2 put `hiddenAt` earlier than both `measA` and `measB` in every frame.
4. **Converse (`reverse`).** `Result` implies `Hypothesis`, because the dependence clause is part of `Result`.
5. **`needs`.** The world from `notAlways` does not satisfy `Hypothesis`. By step 4 it therefore cannot satisfy `Result` either.

## Why the hypothesis is needed
`Result` claims that a future setting really does change the hidden law. The geometry (step 2) only explains why that dependence counts as backward in time in every frame. Without retrocausality there is nothing for the geometry to apply to. In the world from `notAlways` the hidden law does not depend on either setting, so `Result` fails there (`needs`). Because `Result` and `Hypothesis` are equivalent, `Result` is a frame-independent restatement of the hypothesis. It is not a weaker consequence.

```lean
open MeasureTheory ProbabilityTheory

/-- Time coordinate of event `p` in the inertial frame moving with velocity `v`
(up to the positive Lorentz factor, which does not affect ordering). -/
def frameTime (v : ℝ × ℝ × ℝ) (p : Event) : ℝ :=
  p.t - (v.1 * p.x + v.2.1 * p.y + v.2.2 * p.z)

/-- `v` is a velocity slower than light. -/
def Subluminal (v : ℝ × ℝ × ℝ) : Prop :=
  v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 < 1

/-- `p` happens strictly before `q` in every inertial frame. -/
def EarlierInEveryFrame (p q : Event) : Prop :=
  ∀ v : ℝ × ℝ × ℝ, Subluminal v → frameTime v p < frameTime v q

/-- A future setting on one wing (other setting fixed) changes the law of the hidden
state on a non-null set of pasts, and the hidden state sits at an event that is
earlier than both measurement events in every inertial frame. -/
def Result (w : World) : Prop :=
  (∃ (a a' : Fin w.sA) (b : Fin w.sB),
      (¬ ∀ᵐ o ∂w.past, w.hidden a b o = w.hidden a' b o) ∧
      EarlierInEveryFrame w.hiddenAt w.measA ∧
      EarlierInEveryFrame w.hiddenAt w.measB) ∨
  (∃ (a : Fin w.sA) (b b' : Fin w.sB),
      (¬ ∀ᵐ o ∂w.past, w.hidden a b o = w.hidden a b' o) ∧
      EarlierInEveryFrame w.hiddenAt w.measA ∧
      EarlierInEveryFrame w.hiddenAt w.measB)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The headline English claim says what `Result` says. In one disjunct, a change in one wing's setting changes the hidden law on a non-null set of pasts, and `hiddenAt` is earlier than `measA` and `measB` for every frame time `t − v·x` with `|v| < 1`. Dropping the Lorentz factor doesn't change the ordering. The surrounding prose adds interpretation ("influence runs back", "Price's zigzag", "backward leg is backward in time absolutely"). That is a reading of a counterfactual dependence of `hidden` on the settings, which the `Hypothesis` definition already builds in. It does not add anything formal, so I accept the match.
- **From wild: no.** `Result` is just `Hypothesis` plus a geometric fact. That fact comes entirely from the modelling fields `hidden_before_A` and `hidden_before_B`, which every `World` carries whether or not the hypothesis holds. It also uses known mathematics: causal (timelike or lightlike) precedence is the same in every inertial frame. That is textbook special relativity, and here it is proved with Cauchy–Schwarz. The proof uses the retrocausal part only by copying it into the conclusion. The write-up admits this: "`Result` and `Hypothesis` are equivalent… a frame-independent restatement of the hypothesis." The `needs` theorem only shows that the conjunct that restates the hypothesis is not trivial. Nothing new is derived from retrocausality. This is a restatement and should not be kept.
- **Novelty: known.** That settings can affect the shared past of both wings, along a "zigzag" path that every inertial frame agrees on, is the standard Costa de Beauregard / Price / Wharton picture. "How Retrocausality Helps" states that the zigzag path "is clearly Lorentz invariant". Search used: "Price Wharton retrocausality zigzag Bell correlations hidden variable depends on future measurement settings Lorentz invariant".
- **Verdict:** discard.

Sources:
- [Disentangling the Quantum World (Price & Wharton 2015)](https://ar5iv.arxiv.org/html/1508.01140)
- [How Retrocausality Helps (arXiv 1706.02290)](https://arxiv.org/pdf/1706.02290)
- [Bell Correlations and the Common Future (arXiv 1708.04194)](https://arxiv.org/pdf/1708.04194)
- [Price-Wharton Constrained Colliders: Co-Causation or No Causation? (arXiv 2406.19419)](https://arxiv.org/html/2406.19419v1)
- [Price 2010, arXiv 1002.0906](https://arxiv.org/abs/1002.0906)
