# Retrocausal dependence runs backward in time in every inertial frame

- Hypothesis: #3 Retrocausality ([file](../../hypotheses/003-retrocausality.md), [Lean](../../formal/H003.lean))
- Date: 2026-11-29
- Status: REJECTED
- Lean: [003-retrocausal-dependence-runs-backward-in-time-in-every-inerti-try2.lean](003-retrocausal-dependence-runs-backward-in-time-in-every-inerti-try2.lean)

## Result

Suppose a hidden-state account of a two-wing quantum experiment is retrocausal. Then one wing has two distinct measurement settings with the following properties.

1. **The hidden law changes.** Hold the complete past and the other wing's setting fixed. Switching between the two settings changes the law of the hidden state, for a set of pasts that is not null.
2. **The direction is the same in every frame.** In every inertial frame, the measurement event where that setting is fixed comes strictly later than the event where the hidden state is located. Every frame here means every boost velocity v with |v| < 1, using the Lorentz-boosted time t' = (t - v·r)/√(1 - |v|²).

So the setting-to-hidden-state dependence is not something a change of frame could reinterpret as forward causation. The cause comes after its effect in every frame. Bell-type influences between the two spacelike-separated wings are different: their time order depends on the frame.

## How it follows from the hypothesis

1. **Pick the wing.** The hypothesis gives either wing A (settings a, a′, with b fixed) or wing B (settings b, b′, with a fixed). On that wing, the hidden kernels are not almost everywhere equal.
2. **The settings are distinct.** If a = a′, the two kernels would be identical, and almost-everywhere equality would hold trivially. So a ≠ a′, and likewise b ≠ b′.
3. **Write out the light-cone condition.** The hidden state precedes the measurement event of the chosen wing (`hidden_before_A` / `hidden_before_B`). So Δt > 0 and |Δr|² ≤ Δt².
4. **Cauchy-Schwarz.** The Lagrange identity gives (v·Δr)² ≤ |v|²|Δr|².
5. **Bound by the light cone.** Combining steps 3 and 4 gives (v·Δr)² ≤ |v|²Δt². Because |v|² < 1 and Δt² > 0, this is strictly less than Δt². Since Δt > 0, it follows that v·Δr < Δt (lemma `dot_lt`).
6. **Boosted times are ordered.** Step 5 says t_hidden - v·r_hidden < t_meas - v·r_meas. Dividing by the positive factor √(1 - |v|²) keeps the inequality, so the hidden event's boosted time is strictly smaller (lemma `later_all_frames`).
7. **Combine.** Steps 1, 2 and 6 together give `Result` (theorem `main`).

## Why the hypothesis is needed

The frame ordering holds in every `World`. The dependence on a distinct future setting does not. In the world from `notAlways`, every setting leads to the same hidden kernel, so `Result` fails there. This is theorem `needs`, derived from the converse theorem `reverse`. Since `Result` also implies `Hypothesis`, the frame-invariant backward-in-time dependence is exactly what the retrocausal assumption adds.

```lean
open MeasureTheory ProbabilityTheory

/-- Time coordinate of event `p` in the inertial frame moving with velocity `(vx, vy, vz)`. -/
def boostT (vx vy vz : ℝ) (p : Event) : ℝ :=
  (p.t - (vx * p.x + vy * p.y + vz * p.z)) / Real.sqrt (1 - (vx ^ 2 + vy ^ 2 + vz ^ 2))

/-- `q` is strictly later than `p` in every inertial frame. -/
def LaterInEveryFrame (p q : Event) : Prop :=
  ∀ vx vy vz : ℝ, vx ^ 2 + vy ^ 2 + vz ^ 2 < 1 → boostT vx vy vz p < boostT vx vy vz q

/-- Some pair of distinct settings on one wing changes the law of the hidden state
(on a non-null set of pasts), and that wing's measurement event is later than the
hidden state in every inertial frame. -/
def Result (w : World) : Prop :=
  (∃ (a a' : Fin w.sA) (b : Fin w.sB), a ≠ a' ∧
      (¬ ∀ᵐ o ∂w.past, w.hidden a b o = w.hidden a' b o) ∧
      LaterInEveryFrame w.hiddenAt w.measA) ∨
  (∃ (a : Fin w.sA) (b b' : Fin w.sB), b ≠ b' ∧
      (¬ ∀ᵐ o ∂w.past, w.hidden a b o = w.hidden a b' o) ∧
      LaterInEveryFrame w.hiddenAt w.measB)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The numbered claims (1) and (2) do match `Result`. The English then goes further than `Result`. It says "The cause comes after its effect in every frame." `Result` only shows that the law of the hidden state varies across a counterfactual index `a ↦ hidden a b`; nothing in it says that index is a cause. The English also says the dependence "is not something a change of frame could reinterpret as forward causation." That is interpretation, and the formal statement says nothing about it. Finally, it contrasts this with "Bell-type influences" between the wings having a frame-dependent order. No such influence appears in `Result`, which never uses `spacelike`. These additions go beyond what was proved, so the answer is NO.
- **FROM_WILD:** `Result` comes from three pieces:
  - the `Hypothesis` disjunct, copied over unchanged;
  - `a ≠ a'`, which follows trivially because a = a′ would make the kernels identical, so `¬∀ᵐ` could not hold;
  - `LaterInEveryFrame hiddenAt measA/B`.
  
  The third piece comes entirely from the modelling fields `hidden_before_A/B`, which every `World` has. It is the textbook fact that if one event is in another's causal future, every boost preserves their time order. That is Cauchy–Schwarz plus |v| < 1. The retrocausal part only selects a wing and is passed through untouched. In substance, `Result` is `Hypothesis` ∧ (a fact true in every World). It is a restatement with a known relativity lemma attached, and the proof itself says `Result` ⇔ `Hypothesis`. The "backward in every frame" framing was put in by the definitions (the hidden state is placed in the past light cone of the measurements); the retrocausality assumption does not produce it.
- **NOVELTY:** Two parts are standard. The time order of timelike-separated events is Lorentz-invariant (textbook special relativity). And retrocausal accounts place the hidden variables in the past light cone of the settings, so their influence is backward in every frame. This is exactly how Price and Price–Wharton make retrocausality Lorentz-invariant. Searched "retrocausal hidden variable Lorentz invariant future measurement setting timelike past light cone Price Wharton".
- **Verdict:** Not worth keeping. It is a definitional repackaging of the hypothesis plus a textbook kinematic fact.

Sources:
- [Price, arXiv:1002.0906](https://www.arxiv.org/pdf/1002.0906v3)
- [Price & Wharton, arXiv:1307.7744](https://arxiv.org/pdf/1307.7744)
- [Price & Wharton, arXiv:2309.10969](https://arxiv.org/html/2309.10969v3)
- [SEP, Retrocausality in Quantum Mechanics](https://plato.stanford.edu/archives/sum2023/entries/qm-retrocausality/)
