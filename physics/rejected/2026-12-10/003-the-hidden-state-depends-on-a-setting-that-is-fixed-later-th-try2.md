# The hidden state depends on a setting that is fixed later than it in every inertial frame

- Hypothesis: #3 Retrocausality ([file](../../hypotheses/003-retrocausality.md), [Lean](../../formal/H003.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [003-the-hidden-state-depends-on-a-setting-that-is-fixed-later-th-try2.lean](003-the-hidden-state-depends-on-a-setting-that-is-fixed-later-th-try2.lean)

## Result

Take any hidden-state account of a two-wing experiment that is retrocausal in the sense of the hypothesis. Then there is one wing and two genuinely different settings on that wing, with the other setting held fixed, such that:

1. switching between them changes the law of the hidden state for a set of pasts of positive probability; and
2. every inertial observer moving at a velocity v with |v| < 1 sees the event where that setting is fixed as strictly later than the event where the hidden state sits.

In the Lean statement, `boostedDelay v p q` is the elapsed time from p to q in the frame moving with velocity v, divided by the positive factor γ. So the hidden state depends on a choice made in its absolute future. No change of frame can turn this dependence into an ordinary forward-in-time influence, or into one between simultaneous events. The backward direction of the influence does not depend on frame or convention.

## How it follows from the hypothesis

1. **Kinematic lemma (`key`).** Let dt > 0 with dx² + dy² + dz² ≤ dt², and let a² + b² + c² < 1. Then dt − (a·dx + b·dy + c·dz) > 0.
   - Cauchy-Schwarz in three dimensions comes from Lagrange's identity: the gap between (Σa²)(Σdx²) and (a·dx + b·dy + c·dz)² is a sum of three squares.
   - So the square of the dot product is at most |v|²·dt², which is strictly less than dt².
   - If the dot product were at least dt, its square would be at least dt². That is a contradiction.
2. **Time order is frame-independent (`delay_pos`).** Apply step 1 to `Precedes p q`. It gives `boostedDelay v p q > 0` for every subluminal v.
3. **Where the dependence comes from (`main`).** The hypothesis gives either a pair of A-settings a, a' (with b fixed) or a pair of B-settings b, b' (with a fixed), where the hidden kernels differ on a non-null set of pasts.
4. **The settings really differ.** If a = a' (or b = b'), the two kernels would be identical for every past, which contradicts step 3. So the dependence is on an actual change of setting.
5. **The setting is in the future in every frame.** The world's built-in fact `hidden_before_A` (or `hidden_before_B`) is fed into step 2. So in every inertial frame, the event where the influencing setting is fixed comes strictly after the hidden state.
6. **Converse (`reverse`).** Dropping the extra parts of the Result gives back the hypothesis. So the Result is equivalent to the hypothesis, and adds frame-invariant timing to it.

## Why the hypothesis is needed

Look at a world whose hidden-state law ignores the settings (the constant-kernel world `mkW`, as in `notAlways`). For every past, switching any setting leaves the kernel unchanged, so neither disjunct of the Result can hold.

The kinematic part (steps 1 and 2) holds in every world. What the hypothesis supplies is that the hidden state actually depends on a setting at those future events. Without that, the Result is false. With it, the dependence runs backward in time in every inertial frame. This is the "effects precede causes" content, now stated without reference to any frame.

```lean
open MeasureTheory ProbabilityTheory

/-- Elapsed time from `p` to `q` as measured by an inertial observer moving with
velocity `v` (c = 1), divided by the positive Lorentz factor γ:
`γ⁻¹ (t'_q - t'_p) = (t_q - t_p) - v · (x_q - x_p)`. -/
def boostedDelay (v : Fin 3 → ℝ) (p q : Event) : ℝ :=
  (q.t - p.t) - (v 0 * (q.x - p.x) + v 1 * (q.y - p.y) + v 2 * (q.z - p.z))

/-- `v` is the velocity of a possible inertial observer. -/
def Subluminal (v : Fin 3 → ℝ) : Prop :=
  v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 < 1

/-- The law of the hidden state depends (on a non-null set of pasts) on switching
between two distinct settings of one wing, and every inertial observer sees that
wing's setting being fixed strictly after the hidden state. -/
def Result (w : World) : Prop :=
  (∃ (a a' : Fin w.sA) (b : Fin w.sB), a ≠ a' ∧
      (¬ ∀ᵐ o ∂w.past, w.hidden a b o = w.hidden a' b o) ∧
      ∀ v, Subluminal v → 0 < boostedDelay v w.hiddenAt w.measA) ∨
  (∃ (a : Fin w.sA) (b b' : Fin w.sB), b ≠ b' ∧
      (¬ ∀ᵐ o ∂w.past, w.hidden a b o = w.hidden a b' o) ∧
      ∀ v, Subluminal v → 0 < boostedDelay v w.hiddenAt w.measB)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English is faithful to `Result`. Result is the Hypothesis plus three additions: (i) a ≠ a′ (or b ≠ b′); (ii) a positive boosted delay for every subluminal v; (iii) the equivalence back to the Hypothesis, which the English states correctly. Phrases like "No change of frame can turn this into a forward-in-time influence" are interpretation layered on a timing fact, but they don't claim more than the Lean statement supports. One small point: `Precedes` uses ≤, so null separation is allowed. The strict inequality still holds because |v| < 1, so this is fine.
- **From wild: no.** Each part of Result beyond the Hypothesis comes from somewhere other than the retrocausal assumption:
  - (i) a ≠ a′ is trivial. If a = a′, the two kernels are the same, so the dependence disjunct would be false.
  - (ii) the "later in every inertial frame" part is the standard fact that Lorentz boosts keep the time order of causally related events. It uses Cauchy–Schwarz and nothing from the hypothesis.
  - It is then applied to `hidden_before_A` / `hidden_before_B`, which are built into every `World` as fields of the structure. So "the setting is in the absolute future of the hidden state" is a modelling assumption, not a consequence of retrocausality.
  - The dependence part is the Hypothesis copied word for word. The `reverse` lemma confirms that Result is just the Hypothesis plus kinematic facts about the model. That makes Result a restatement with no new content. The write-up's own "why the hypothesis is needed" section concedes this: the hypothesis supplies only the disjunct it already states.
- **Novelty: known.** Retrocausal accounts (Price; Price and Wharton) are explicitly about hidden variables that depend on measurement settings in their future light cone. The motivation is that this ordering is Lorentz-invariant, unlike a preferred-frame nonlocal influence. That frame-invariant time order of timelike/null-separated events holds is textbook special relativity. A search did not turn up the exact composite statement, but nothing in it goes beyond those sources. Sources:
  - [Price, arXiv:1002.0906](https://ar5iv.labs.arxiv.org/html/1002.0906)
  - [Price & Wharton, arXiv:1307.7744](https://arxiv.org/pdf/1307.7744)
  - [Price & Wharton, arXiv:1510.06712](https://arxiv.org/pdf/1510.06712.pdf)
  - [Evans, Price & Wharton, arXiv:1506.08925](https://arxiv.org/pdf/1506.08925)
  - [Lorentz-invariant retrocausal hidden variables, arXiv:1904.08134](https://arxiv.org/pdf/1904.08134)
- **Verdict:** not worth keeping. It is the Hypothesis plus a structure field plus standard special relativity.
