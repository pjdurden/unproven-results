# Every inertial observer sees a later measurement setting change the law of an earlier hidden state

- Hypothesis: #3 Retrocausality ([file](../../hypotheses/003-retrocausality.md), [Lean](../../formal/H003.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [003-every-inertial-observer-sees-a-later-measurement-setting-cha-try2.lean](003-every-inertial-observer-sees-a-later-measurement-setting-cha-try2.lean)

## Result

Assume the hypothesis holds in a two-wing experiment. Pick any inertial observer, moving with any velocity v where |v| < 1, and use that observer's time coordinate t' = γ(t − v·x). Then:

- one of the two measurement events has a setting that changes the law of the hidden state, with the complete past and the other setting held fixed, on a non-null set of pasts;
- in that observer's coordinates, that measurement happens strictly after the hidden state;
- in that observer's coordinates, both measurements happen strictly after the hidden state.

So no change of inertial frame turns this setting dependence into forward-in-time influence. The setting always comes later than the hidden state it affects. The hidden state also comes before the other wing's measurement in every frame, even though the two measurements are spacelike separated and have no frame-independent time order.

## How it follows from the hypothesis

1. **Lagrange identity.** For any velocity v and any displacement Δx, (v·Δx)² ≤ |v|²|Δx|². The gap equals a sum of three squared cross terms.
2. **Causal past bound.** Suppose p is in the causal past of q, so |Δx|² ≤ Δt² with Δt > 0. Then |v|²|Δx|² ≤ |v|²Δt², and if |v|² < 1 this is strictly less than Δt². So (v·Δx)² < Δt², and because Δt > 0, v·Δx < Δt.
3. **Boosted time order.** From step 2, the unscaled difference (q.t − v·q) − (p.t − v·p) is positive. Multiplying by γ = (1 − |v|²)^(−1/2) > 0 keeps the sign. So every inertial observer puts p strictly before q (`precedes_obsTime`).
4. **Apply to the World.** `hidden_before_A` and `hidden_before_B` say the hidden-state event is in the causal past of both measurements. By step 3, every observer puts it before both of them.
5. **Use the hypothesis.** It names a wing whose setting changes the hidden law on a non-null set of pasts. Take m to be that wing's measurement event. By step 4, every observer places m after the hidden state. This proves `Result`.

## Why the hypothesis is needed

Take the world from `notAlways`, where the hidden law is the same for every setting. For the observer at rest (v = 0), `Result` would supply a measurement whose setting changes the hidden law on a non-null set of pasts. That would give back the hypothesis, which fails in this world. So `Result` is false there (`needs`).

The time-ordering parts hold in every World. The setting dependence is what can fail, and only the hypothesis supplies it.

```lean
/-- Time coordinate assigned to event `p` by an inertial observer moving with velocity
`(v1, v2, v3)` (c = 1): `t' = γ (t - v·x)` with `γ = (1 - |v|²)^(-1/2)`. -/
def obsTime (v1 v2 v3 : ℝ) (p : Event) : ℝ :=
  (p.t - (v1 * p.x + v2 * p.y + v3 * p.z)) * (Real.sqrt (1 - (v1 ^ 2 + v2 ^ 2 + v3 ^ 2)))⁻¹

/-- The setting chosen at measurement event `m` changes the law of the hidden state
(complete past and the other setting fixed) on a non-null set of pasts. -/
def SettingShapesHidden (w : World) (m : Event) : Prop :=
  (m = w.measA ∧ ∃ (a a' : Fin w.sA) (b : Fin w.sB),
      ¬ ∀ᵐ o ∂w.past, w.hidden a b o = w.hidden a' b o) ∨
  (m = w.measB ∧ ∃ (a : Fin w.sA) (b b' : Fin w.sB),
      ¬ ∀ᵐ o ∂w.past, w.hidden a b o = w.hidden a b' o)

/-- Every inertial observer sees a measurement setting shape the hidden state, and sees
that hidden state strictly earlier than that measurement and than both measurements. -/
def Result (w : World) : Prop :=
  ∀ v1 v2 v3 : ℝ, v1 ^ 2 + v2 ^ 2 + v3 ^ 2 < 1 →
    ∃ m : Event, SettingShapesHidden w m ∧
      obsTime v1 v2 v3 w.hiddenAt < obsTime v1 v2 v3 m ∧
      obsTime v1 v2 v3 w.hiddenAt < obsTime v1 v2 v3 w.measA ∧
      obsTime v1 v2 v3 w.hiddenAt < obsTime v1 v2 v3 w.measB
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: Not worth keeping. The English matches the Lean `Result`. The only extra is the line "no change of inertial frame turns this into forward-in-time influence". That is interpretation, but it doesn't claim more than the formal content, which is: the setting dependence holds, and in every boosted frame the hidden-state event comes before the chosen measurement and before both measurements.

`Result` is the hypothesis joined to a textbook kinematic fact:
(a) `SettingShapesHidden w m` is `Hypothesis w` restated, with m set to measA or measB depending on which disjunct holds. It is the same predicate with an event label added. The `needs` argument only confirms that the result contains the hypothesis.
(b) Every ordering clause follows from the World fields `hidden_before_A` and `hidden_before_B`, which are modelling assumptions. It also uses the standard fact that timelike/causal order is the same in every inertial frame (Lagrange/Cauchy–Schwarz on v·Δx). This holds in every World whether retrocausal or not, as the write-up admits.
So the wild part, a future setting shaping the hidden state, is used only to repeat itself. Nothing physical is derived from it: no constraint on correlations, no Lorentz-invariant account of Bell, no test.

Novelty: the invariance of causal order under boosts is standard special relativity. The point that retrocausal models keep the cause (the setting) in the future light cone of the hidden variable in every frame is a stated motivation for these models. It is in Price (arXiv:1002.0906), the Sutherland/Wharton line of work, and the Lorentz-invariant retrocausal hidden-variable literature.

Search: "retrocausal hidden variable depends on future measurement setting Lorentz invariant time order causal past every inertial frame".

Sources:
- [Price, Does Time-Symmetry Imply Retrocausality?](https://arxiv.org/pdf/1002.0906)
- [Lorentz-invariant, retrocausal, and deterministic hidden variables](https://arxiv.org/abs/1904.08134v1)
- [Causally Symmetric Bohm Model – Revised](https://philsci-archive.pitt.edu/3606/1/Causally_Symmetric_Bohm_Model_-_Revised.pdf)
- [Dispelling the Quantum Spooks](https://arxiv.org/pdf/1307.7744)
