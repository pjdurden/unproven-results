# Retrocausal setting dependence points into the past in every inertial frame

- Hypothesis: #3 Retrocausality ([file](../../hypotheses/003-retrocausality.md), [Lean](../../formal/H003.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [003-retrocausal-setting-dependence-points-into-the-past-in-every-try2.lean](003-retrocausal-setting-dependence-points-into-the-past-in-every-try2.lean)

## Result
Take any World that satisfies the hypothesis. Then pick any inertial frame, moving with any velocity v where |v| < 1. In that frame, some measurement wing has both of these properties:
- Changing that wing's setting, with the other setting held fixed, changes the law of the hidden state on a non-null set of pasts.
- That wing's measurement event has a strictly later boosted time, t' = (t − v·x)/√(1 − |v|²), than the event where the hidden state is located.

So whatever frame you pick, the setting that changes the hidden state is chosen later than that hidden state exists. No change of frame can turn this influence into ordinary forward causation. This is the opposite of a Bell-type influence between the two spacelike-separated wings, whose time order depends on the frame.

## How it follows from the hypothesis
1. **Pick the wing.** The hypothesis is a disjunction. Either wing A's setting changes the hidden law (with b fixed), or wing B's setting does (with a fixed). The proof takes whichever case holds.
2. **Use the causal ordering.** The World puts the hidden state's location in the causal past of both measurement events: Δt > 0 and |Δx|² ≤ Δt².
3. **Bound the dot product (Cauchy–Schwarz in three dimensions).** (v·Δx)² ≤ |v|²|Δx|². In the proof this is the Lagrange identity: the difference is a sum of squares, which `nlinarith` checks.
4. **Combine with the light cone.** Since |Δx|² ≤ Δt², we get |v|²|Δx|² ≤ |v|²Δt². Since |v| < 1 and Δt > 0, |v|²Δt² < Δt². So (v·Δx)² < Δt².
5. **Remove the square.** Δt > 0, so v·Δx < Δt. Otherwise squaring would give Δt² ≤ (v·Δx)², contradicting step 4.
6. **Divide by the Lorentz factor.** The boosted time difference is (Δt − v·Δx)/√(1 − |v|²). √(1 − |v|²) > 0, so the difference is positive.
7. **Conclude.** The wing from step 1 is later than the hidden state's location in every subluminal frame, and its setting changes the hidden law.

## Why the hypothesis is needed
The Result says a setting-dependent influence exists. Without retrocausality there may be none: the World from `notAlways` has hidden laws that never depend on the settings. At v = 0 neither disjunct of the Result holds there, so the Result fails. That World exists without assuming the hypothesis, and the `needs` theorem below proves the Result fails for it.

Steps 2 to 6 (the frame-independent time ordering) hold in every World. That part is the kinematic content the hypothesis gains here, not something that needs the hypothesis. The setting-dependence half of the Result is taken directly from the hypothesis.

```lean
open MeasureTheory ProbabilityTheory

/-- Time coordinate of event `e` in the inertial frame moving with velocity
`(vx, vy, vz)` (units with c = 1). -/
def boostedTime (vx vy vz : ℝ) (e : Event) : ℝ :=
  (e.t - (vx * e.x + vy * e.y + vz * e.z)) / Real.sqrt (1 - (vx ^ 2 + vy ^ 2 + vz ^ 2))

/-- Changing the setting on wing A, with B's setting fixed, changes the hidden law
on a non-null set of pasts. -/
def SettingAShiftsHidden (w : World) : Prop :=
  ∃ (a a' : Fin w.sA) (b : Fin w.sB), ¬ ∀ᵐ o ∂w.past, w.hidden a b o = w.hidden a' b o

/-- Changing the setting on wing B, with A's setting fixed, changes the hidden law
on a non-null set of pasts. -/
def SettingBShiftsHidden (w : World) : Prop :=
  ∃ (a : Fin w.sA) (b b' : Fin w.sB), ¬ ∀ᵐ o ∂w.past, w.hidden a b o = w.hidden a b' o

/-- In every subluminal inertial frame, some wing's setting changes the hidden law
and that wing's measurement happens strictly later than the hidden state. -/
def Result (w : World) : Prop :=
  ∀ vx vy vz : ℝ, vx ^ 2 + vy ^ 2 + vz ^ 2 < 1 →
    (SettingAShiftsHidden w ∧
        boostedTime vx vy vz w.hiddenAt < boostedTime vx vy vz w.measA) ∨
    (SettingBShiftsHidden w ∧
        boostedTime vx vy vz w.hiddenAt < boostedTime vx vy vz w.measB)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
**Match.** The "Result" section of the English says what the Lean `Result` says. For every frame with v² < 1, some wing's setting changes the hidden-state law on a non-null set of pasts, and that wing's boosted time is later than `hiddenAt`. Two English sentences go further but don't break the match. "No change of frame can turn this influence into ordinary forward causation" just restates the result. "The opposite of a Bell-type influence between spacelike wings" is commentary; the Lean says nothing about it. One small gap: the English says the setting is "chosen later". The Lean only says the measurement event is later. The `World` docstring places the setting at the measurement event, but no field enforces that.

**From the wild part.** No. The Result is the Hypothesis joined to a fact that is already built into the model:
- **The setting-dependence half** is the Hypothesis disjunction copied unchanged. `SettingAShiftsHidden` and `SettingBShiftsHidden` are its two disjuncts, word for word, so this is a restatement.
- **The time-ordering half** comes from the modelling fields `hidden_before_A` and `hidden_before_B`. `World` puts the hidden state in the causal past of both measurements by definition. That a timelike or lightlike future-directed separation keeps its time order under every subluminal boost is textbook special relativity: Cauchy–Schwarz plus |Δx| ≤ Δt. The authors admit this themselves: steps 2–6 "hold in every World."
- **Nothing links the two halves.** The proof picks a wing from the Hypothesis and applies a kinematic lemma that holds for both wings anyway. Because of the modelling, any setting-dependence of `hidden` counts as "retrocausal".
- **The `needs` argument is circular.** The Result fails without the Hypothesis only because the Result contains the Hypothesis as a conjunct. The model uses none of the physics that makes the idea interesting. Non-signalling, Bell violation, `LocallyCausal` and `FreeSettings` are all defined but never used. No CHSH-violating state appears. Nothing derives the Lorentz-invariant account of Bell correlations that is supposed to be the payoff.
- **The `sat` witness is trivial:** dimension 1, one outcome, and the hidden law varies with an idle setting.

**Novelty.** Known. Time order is frame-independent for causally related events (standard SR). The "Parisian zigzag" literature already makes the specific point: retrocausal influence that runs along timelike or lightlike segments through the past light cones is Lorentz invariant and needs no preferred frame. That is exactly the selling point of Price/Wharton-style models, unlike Bohmian mechanics. This result adds nothing to the literature.

**Verdict:** don't keep it. It's a tautology plus a textbook lemma.

Sources:
- [Price & Wharton, Disentangling the Quantum World (arXiv:1508.01140)](https://ar5iv.arxiv.org/html/1508.01140)
- [Bell Correlations and the Common Future (arXiv:1708.04194)](https://arxiv.org/pdf/1708.04194)
- [How Retrocausality Helps (arXiv:1706.02290)](https://arxiv.org/pdf/1706.02290)
- [Stuckey & Silberstein, Price-Wharton Constrained Colliders (arXiv:2406.19419)](https://arxiv.org/html/2406.19419v1)
- [arXiv:2102.02392](https://arxiv.org/pdf/2102.02392.pdf)
- [Price, arXiv:1002.0906](https://arxiv.org/abs/1002.0906)
