# Retrocausal dependence runs backward in time in every inertial frame

- Hypothesis: #3 Retrocausality ([file](../../hypotheses/003-retrocausality.md), [Lean](../../formal/H003.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [003-retrocausal-dependence-runs-backward-in-time-in-every-inerti-try2.lean](003-retrocausal-dependence-runs-backward-in-time-in-every-inerti-try2.lean)

## Result
Take any hidden-state account of a two-wing quantum experiment in which the hidden state's law depends on a future setting. Then there is a measurement event p with three properties:
1. Changing the setting chosen at p, with the complete past and the other setting held fixed, changes the law of the hidden state on a non-null set of pasts.
2. Every inertial observer, whatever their velocity v with |v| < 1, puts p strictly later than the hidden state.

So the setting that does the influencing comes later than what it influences, and this time order is the same in all frames. Influence between spacelike-separated events behaves differently: its time order depends on the observer, which is why action at a distance conflicts with relativity. The backward dependence here is Lorentz invariant. No boost can make it look like ordinary forward causation, and no boost can reverse it.

A Lorentz boost with velocity v changes time differences to Δt' = γ(Δt − v·Δx), where γ > 0. So "p is later than q in the frame moving with velocity v" is the same as v·Δx < Δt. That is the condition stated in Lean.

## How it follows from the hypothesis
1. The hypothesis gives one of two cases. Either some change of setting on wing A (a to a', with b fixed) changes the hidden law on a non-null set of pasts, or some change on wing B does. Each setting is fixed at its own measurement event, measA or measB.
2. In both cases, the hidden state's location lies in the causal past of that measurement event (`hidden_before_A` / `hidden_before_B`). Write Δt > 0 and |Δx|² ≤ Δt².
3. Lemma `later_of_precedes`: for any v with |v|² < 1, the Lagrange identity gives the Cauchy–Schwarz inequality (v·Δx)² ≤ |v|²|Δx|². Then |v|²|Δx|² ≤ |v|²Δt², and since Δt² > 0 and |v|² < 1, this is strictly less than Δt². So (v·Δx)² < Δt².
4. Because Δt > 0, step 3 gives v·Δx < Δt. So the boosted time difference γ(Δt − v·Δx) is positive in every frame.
5. Combining step 1 with steps 2 to 4 for the matching measurement event gives Result.

## Why the hypothesis is needed
In the world `mkW` where every setting gives the same constant hidden kernel (the `notAlways` world), no setting change alters the hidden law. So neither disjunct of Result can hold, and Result fails. Result also implies the Hypothesis directly (theorem `reverse`). So Result holds exactly when retrocausal dependence holds, and the new content is that this dependence always points backward in time, the same way in every inertial frame.

```lean
open MeasureTheory ProbabilityTheory

/-- `q` is strictly later than `p` for every inertial observer: for every boost
velocity `v` with `|v| < 1`, the boosted time difference `γ (Δt - v·Δx)` is positive. -/
def LaterInEveryFrame (p q : Event) : Prop :=
  ∀ vx vy vz : ℝ, vx ^ 2 + vy ^ 2 + vz ^ 2 < 1 →
    vx * (q.x - p.x) + vy * (q.y - p.y) + vz * (q.z - p.z) < q.t - p.t

/-- Some measurement event has a setting whose change alters the law of the hidden
state on a non-null set of complete pasts, and that event is later than the hidden
state in every inertial frame. -/
def Result (w : World) : Prop :=
  (∃ (a a' : Fin w.sA) (b : Fin w.sB),
      (¬ ∀ᵐ o ∂w.past, w.hidden a b o = w.hidden a' b o) ∧
        LaterInEveryFrame w.hiddenAt w.measA) ∨
  (∃ (a : Fin w.sA) (b b' : Fin w.sB),
      (¬ ∀ᵐ o ∂w.past, w.hidden a b o = w.hidden a b' o) ∧
        LaterInEveryFrame w.hiddenAt w.measB)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: Result is just the Hypothesis plus the statement that the measurement event lies later than the hidden state in every inertial frame. That second part never uses retrocausality. It follows from the structure fields `hidden_before_A` and `hidden_before_B`, which say the hidden state sits in the causal past of each measurement, combined with Cauchy–Schwarz. So Result is equivalent to the Hypothesis plus a textbook fact: events in each other's causal past keep their time order in every frame. The English admits this ("Result holds exactly when retrocausal dependence holds"). The wild part is only carried along as a conjunct, so FROM_WILD is NO.

MATCH fails for three reasons:
(a) The English promises "three properties" but lists two.
(b) The English says the influencing setting is chosen at p. Formally, the setting is linked to `measA`/`measB` only by a docstring. Nothing in Lean ties `hidden a b` to the event `measA`. The only formal tie is that the index `a` is called the "A setting", so "the setting at p, later than what it influences" is an interpretation, not a theorem.
(c) "No boost can make it look like ordinary forward causation" and "this time order is the same in all frames" are only covered for boosts with |v|<1 applied to a timelike or null-separated pair. The claim also says the backward dependence is "Lorentz invariant" as a physical statement. Lean does not formalize that.

Novelty: zigzag retrocausal accounts go back to Costa de Beauregard and were developed by Price and Wharton. In them, influence runs along timelike or lightlike paths inside past lightcones, and that is the standard reason these accounts are said to fit relativity. Timelike order being the same in every frame is textbook special relativity. One standard search found nothing stating this exact formal lemma, but its content is a direct consequence of known material.

Verdict: not worth keeping. Result is a restatement of the Hypothesis plus a standard relativity lemma that comes from the modelling assumptions.

Sources:
- [Price & Wharton, Disentangling the Quantum World](https://ar5iv.arxiv.org/html/1508.01140)
- [SEP: Retrocausality in Quantum Mechanics](https://plato.stanford.edu/archives/sum2026/entries/qm-retrocausality/)
- [Bell Correlations and the Common Future](https://arxiv.org/pdf/1708.04194)
- [Price & Wharton 2021](https://arxiv.org/pdf/2101.05370v2)
- [Bell Correlations via Constrained Colliders](https://ar5iv.labs.arxiv.org/html/2404.13928)
- [Price 2010 (source of the hypothesis)](https://arxiv.org/abs/1002.0906)
