# Retrocausal dependence runs backward in time in every inertial frame

- Hypothesis: #3 Retrocausality ([file](../../hypotheses/003-retrocausality.md), [Lean](../../formal/H003.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [003-retrocausal-dependence-runs-backward-in-time-in-every-inerti-try2.lean](003-retrocausal-dependence-runs-backward-in-time-in-every-inerti-try2.lean)

## Result

Take any World where the hypothesis holds. Then one of its two measurement events, call it q, has two properties:

1. Changing the setting fixed at q changes the law of the hidden state for a non-null set of pasts. The other setting and the complete past are held fixed.
2. The hidden state comes before q in every inertial frame. A frame is a boost with velocity v in any spatial direction, with |v| < 1. Its time coordinate is t' = γ(t − v·x), where γ = 1/√(1 − |v|²).

So no inertial observer can turn this dependence into ordinary forward causation by changing frames. Every frame sees the effect (the law of the hidden state) before its cause (the future setting). This is not true of the two measurement events. They are spacelike separated, so their order depends on the frame.

## How it follows from the hypothesis

1. **Cauchy–Schwarz in three dimensions (`cs` in `dot_lt`).** For any velocity v and displacement d, (v·d)² ≤ |v|²|d|². The gap between the two sides is a sum of three squares.
2. **A boost cannot outrun a causal displacement (`dot_lt`).** Suppose Δt > 0, |d|² ≤ Δt², |v|² < 1 and v·d ≥ Δt. Then Δt² ≤ (v·d)² ≤ |v|²|d|² ≤ |v|²Δt². That gives (1 − |v|²)Δt² ≤ 0, which contradicts Δt > 0 and |v| < 1. So v·d < Δt.
3. **Boosts keep causal order (`boost_lt`).** If p precedes q, step 2 with d = q − p gives p.t − v·p < q.t − v·q. Multiplying by γ > 0 gives t'(p) < t'(q) for every allowed v.
4. **Picking the wing (`main`).** The hypothesis says the hidden law depends either on wing A's setting or on wing B's. Take q to be that wing's measurement event. This gives property 1.
5. **Conclusion (`main`).** The World fields `hidden_before_A` and `hidden_before_B` say the hidden state's event precedes each measurement event, so it precedes q. Step 3 then gives t'(hiddenAt) < t'(q) in every frame, which is property 2.

## Why the hypothesis is needed

The Lorentz geometry in steps 1 to 3 holds in every World. Property 1, that some future setting actually shifts the hidden law, comes only from the hypothesis.

The proof `needs` uses the World `mkW` in which both settings give the same constant kernel, a Dirac mass at 0. There no setting event changes the hidden law, so no event q has property 1 and the Result fails.

```lean
open MeasureTheory ProbabilityTheory

/-- Time coordinate of an event in the inertial frame moving with velocity
`(vx, vy, vz)`, `|v| < 1`: `t' = γ (t - v · x)`. -/
def boostTime (vx vy vz : ℝ) (p : Event) : ℝ :=
  (1 / Real.sqrt (1 - (vx ^ 2 + vy ^ 2 + vz ^ 2))) *
    (p.t - (vx * p.x + vy * p.y + vz * p.z))

/-- The setting fixed at measurement event `q` changes the law of the hidden state,
with the complete past and the other setting held fixed, for a non-null set of pasts. -/
def SettingShiftsHidden (w : World) (q : Event) : Prop :=
  (q = w.measA ∧ ∃ (a a' : Fin w.sA) (b : Fin w.sB),
      ¬ ∀ᵐ o ∂w.past, w.hidden a b o = w.hidden a' b o) ∨
  (q = w.measB ∧ ∃ (a : Fin w.sA) (b b' : Fin w.sB),
      ¬ ∀ᵐ o ∂w.past, w.hidden a b o = w.hidden a b' o)

/-- Some measurement setting shifts the hidden state's law, and in every inertial
frame that setting is fixed strictly later than the hidden state exists. -/
def Result (w : World) : Prop :=
  ∃ q : Event, SettingShiftsHidden w q ∧
    ∀ vx vy vz : ℝ, vx ^ 2 + vy ^ 2 + vz ^ 2 < 1 →
      boostTime vx vy vz w.hiddenAt < boostTime vx vy vz q
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The core English claims line up with `Result`:
  - Some measurement event q is a wing whose setting shifts the hidden law: for a non-null set of pasts, with the past and the other setting held fixed.
  - `hiddenAt` comes before q under every boost with |v|<1.
  - The sentence "no inertial observer can turn this into forward causation" is an interpretation, not a formal claim. But it adds nothing beyond frame-invariant time order, so I count it as a match.
- **FROM_WILD: NO.** `Result` is the hypothesis restated plus a modelling assumption plus a textbook fact:
  - **Restated hypothesis.** `SettingShiftsHidden w q` is literally `Hypothesis`, with each disjunct tagged by `q = measA` or `q = measB`. The wild part is used only to pick a wing. It does no work beyond that.
  - **Modelling assumption.** The "backward in every frame" content comes from the structure fields `hidden_before_A` and `hidden_before_B`. These put the hidden state in the causal past of both measurements by stipulation, in every `World`, including ones where the hypothesis fails.
  - **Textbook fact.** Boosts preserve timelike/null order. The proof gets this from Cauchy–Schwarz.
  - **The `needs` argument shows only this.** Without the hypothesis, the restated disjunct fails. Of course it does. That is not evidence the result depends on the wild idea in any substantive way.
  - **Bottom line.** The theorem amounts to: hypothesis ∧ (hidden state in the past light cone of each measurement) ∧ Lorentz invariance of causal order ⇒ the dependence points into the past in every frame. It is a special case or repackaging, not a consequence of retrocausality.
- **NOVELTY: KNOWN.** In Price/Wharton retrocausal models, the hidden state sits in the overlap of the two past light cones and depends on future settings. That is exactly why they call the models "retrocausal" and Lorentz-invariant: dependence on a setting in the causal future is backward in every frame by construction. Invariance of causal order under boosts is standard special relativity.
- **Search run:** "retrocausality Bell hidden variable depends on future measurement setting Lorentz invariant Price Wharton". Sources:
  - [Price 2010, arXiv:1002.0906](https://www.arxiv.org/pdf/1002.0906v3)
  - [Price & Wharton, "Dispelling the Quantum Spooks", arXiv:1307.7744](https://arxiv.org/pdf/1307.7744)
  - [Wharton & Argaman, "Colloquium: Bell's Theorem and Locally-Mediated Reformulations", arXiv:1906.04313](https://ar5iv.labs.arxiv.org/html/1906.04313). It says mediating parameters must depend on settings in their future.
  - [Evans, Price & Wharton-related, arXiv:1506.08925](https://arxiv.org/pdf/1506.08925)
- **Verdict:** Not worth keeping.
