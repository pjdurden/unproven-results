# Retrocausal influence runs backward in time in every inertial frame

- Hypothesis: #3 Retrocausality ([file](../../hypotheses/003-retrocausality.md), [Lean](../../formal/H003.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [003-retrocausal-influence-runs-backward-in-time-in-every-inertia-try2.lean](003-retrocausal-influence-runs-backward-in-time-in-every-inertia-try2.lean)

## Result
Suppose a world satisfies the hypothesis. Then for one wing of the experiment, A or B, both of the following hold.

1. **No setting-free description.** Hold the other wing's setting fixed. No single law for the hidden state, given the complete past, works for every setting of this wing. Whatever law is proposed, some setting of this wing makes the true law differ from it on a set of pasts with positive probability.
2. **Later in every frame.** This wing's measurement event is strictly later than the hidden-state event in every inertial frame. That means every boost with velocity u, |u| < 1, in any direction. Under such a boost, the time order of the two events is the sign of Δt − u·Δr, and this quantity is positive for every allowed u.

So no change of frame can remove the influence of a free setting choice on the hidden state: every observer agrees it runs from later to earlier. Accounts with spacelike influence are different, because there the "earlier" event depends on the frame.

## How it follows from the hypothesis
1. `boost_pos`: assume T > 0, the squared spatial separation is at most T², and |u|² < 1. Then T − u·Δr > 0. The proof has three steps.
   - Cauchy–Schwarz, in the form of Lagrange's identity, gives (u·Δr)² ≤ |u|²|Δr|².
   - The light-cone bound |Δr|² ≤ T², together with |u|² < 1, then gives (u·Δr)² < T².
   - Since T > 0, this gives u·Δr < T.
2. `later_of_precedes`: if p lies strictly in the causal past of q, then q is later than p in every boosted frame. This is step 1 applied to the coordinate differences.
3. `split`: suppose the hidden-state laws for two settings differ on a non-null set of pasts. Then no candidate law K can agree almost surely with both. If it did, the two laws would agree almost surely with each other.
4. `main`: the hypothesis gives a wing and two of its settings whose laws differ on a non-null set of pasts.
   - Step 3 turns this into "no setting-free law" for that wing.
   - Step 2, applied to `hidden_before_A` or `hidden_before_B`, makes that wing's measurement event later than the hidden event in every frame.

## Why the hypothesis is needed
The counterexample is the `mkW` world where every hidden law is the point mass at 0, whatever the settings. Both wings fail the first clause of Result, because the constant kernel at the point mass at 0 matches every setting exactly. The geometry clause still holds in this world. What is missing is the dependence on the choice, and the hypothesis is what supplies it.

```lean
open MeasureTheory ProbabilityTheory

/-- `q` is strictly later than `p` in every inertial frame: for every boost velocity
`u` with `|u| < 1`, the boosted time difference `γ (Δt - u·Δr)` is positive
(γ > 0, so only the sign of `Δt - u·Δr` matters). -/
def LaterInEveryFrame (p q : Event) : Prop :=
  ∀ u1 u2 u3 : ℝ, u1 ^ 2 + u2 ^ 2 + u3 ^ 2 < 1 →
    (q.t - p.t) - (u1 * (q.x - p.x) + u2 * (q.y - p.y) + u3 * (q.z - p.z)) > 0

/-- One wing's measurement is later than the hidden-state event in every inertial frame,
and with the other setting fixed, no setting-free law of the hidden state reproduces
the laws for all settings of that wing. -/
def Result (w : World) : Prop :=
  (LaterInEveryFrame w.hiddenAt w.measA ∧
      ∃ b : Fin w.sB, ∀ K : Kernel ℝ ℝ, ∃ a : Fin w.sA,
        ¬ ∀ᵐ o ∂w.past, w.hidden a b o = K o) ∨
  (LaterInEveryFrame w.hiddenAt w.measB ∧
      ∃ a : Fin w.sA, ∀ K : Kernel ℝ ℝ, ∃ b : Fin w.sB,
        ¬ ∀ᵐ o ∂w.past, w.hidden a b o = K o)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH problems.** The numbered clauses 1–2 track Result well enough: the same wing appears in both conjuncts, there is ∃b for the fixed other setting, and the order is ∀K ∃a. The headline and the "So…" paragraph go further than Result:
  - They speak of "retrocausal influence" and of "the influence of a free setting choice."
  - Result contains no causal notion. It only says a counterfactual kernel `hidden a b` varies with `a`.
  - FreeSettings is explicitly *not* assumed, and `choose` may correlate with `past`. So "free setting choice" is unsupported. In such a world the variation could equally be read as superdeterministic bookkeeping rather than influence.
  - "Every observer agrees it runs from later to earlier" adds a direction-of-influence reading that Result does not contain.
- **FROM_WILD problems.** Result is the conjunction of two pieces, and neither depends in any substantive way on the wild content.
  - (a) The geometry clause `LaterInEveryFrame` follows only from the modelling field `hidden_before_A/B` (Precedes ⇒ positive boosted Δt). That is textbook special relativity: timelike/causal order is Lorentz-invariant. It holds in every World, as the authors themselves note for the counterexample.
  - (b) The clause "no setting-free K" is a trivial logical restatement of the Hypothesis. If laws for a and a′ differ on a non-null set, no K can a.e. match both. This is just transitivity of a.e. equality.
  - The Hypothesis is used only to select the wing. The physics comes entirely from the assumption that the hidden event sits in the causal past of both measurements. That assumption is built into the definition of World, not into retrocausality.
- **Novelty.** The idea that a retrocausal "zigzag" through the past light cones is Lorentz-invariant, with the backward leg running timelike so that all frames agree on its direction, is standard in the literature:
  - Costa de Beauregard's zigzag
  - Price & Wharton, "Disentangling the Quantum World"
  - Wharton & Argaman / "How Retrocausality Helps", which calls the zigzag "clearly Lorentz invariant"
  - the SEP entry on retrocausality

  The frame invariance of timelike order is elementary.
- **Verdict:** Not worth keeping. It is a restatement of the hypothesis joined to a textbook fact that comes from the setup's own assumptions, and the English text inflates it into a causal claim.

Sources:
- [Disentangling the Quantum World (Price & Wharton)](https://ar5iv.arxiv.org/html/1508.01140)
- [How Retrocausality Helps](https://arxiv.org/pdf/1706.02290)
- [SEP: Retrocausality in Quantum Mechanics](https://plato.stanford.edu/ENTRIES/qm-retrocausality/)
- [Price-Wharton Constrained Colliders: Co-Causation or No Causation?](https://arxiv.org/html/2406.19419v1)
- [Bell Correlations and the Common Future](https://arxiv.org/pdf/1708.04194)
