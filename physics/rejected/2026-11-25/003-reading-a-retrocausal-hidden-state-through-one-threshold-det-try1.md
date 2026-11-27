# Reading a retrocausal hidden state through one threshold detector forces paradoxical and ambiguous loops

- Hypothesis: #3 Retrocausality ([file](../../hypotheses/003-retrocausality.md), [Lean](../../formal/H003.lean))
- Date: 2026-11-25
- Status: REJECTED
- Lean: [003-reading-a-retrocausal-hidden-state-through-one-threshold-det-try1.lean](003-reading-a-retrocausal-hidden-state-through-one-threshold-det-try1.lean)

## Result
A *mechanism* for a given past is any probability space with one random hidden state per pair of settings. Each state must have the law the world prescribes for those settings. A *reader* is a one-bit device: it tests whether the hidden state is at most q and sets the apparatus accordingly. A history with settings s is self-consistent if the state produced under s makes the reader choose s.

In such a world there are two joint settings s and s' that differ on one wing only, a rational threshold q, a number δ > 0, and a measurable non-null set of pasts. For every past in that set, mechanisms exist, and every mechanism has a measurable event of probability at least δ on which both of the following hold:

* With the reader wired one way (s if the state is at most q, otherwise s'), no history is self-consistent. This is a grandfather paradox.
* With the two wires exchanged, at least two histories are self-consistent. This is causal underdetermination.

The same q, δ and wiring work against every mechanism, so correlated noise and fine tuning cannot remove the paradox. A retrocausal hidden state therefore cannot be open to such a reader while also giving every wiring exactly one consistent history. This makes Price's remark that retrocausality requires inaccessible hidden states quantitative. The result concerns models that answer every setting counterfactually. It does not say that such readers can be built.

## How it follows from the hypothesis
1. The hypothesis gives two settings that differ on one wing and whose hidden laws differ on a non-null set of pasts.
2. Rational half-lines form a pi-system generating the Borel sets. If the laws agreed on every rational half-line almost surely, countability would make them agree almost surely. So some rational q separates them (`separate`).
3. One of the two strict inequalities holds on a non-null set. Cutting by 1/n gives a uniform gap δ on a measurable non-null set of pasts (`gap`).
4. For any mechanism, subtracting probabilities gives probability at least δ that the state under s' is at most q while the state under s exceeds q (`mech`).
5. On that event the first wiring contradicts every history, and the exchanged wiring makes both s and s' self-consistent.
6. Mechanisms always exist, by the product measure, so the claim is not vacuous (`mech_exists`).

## Why the hypothesis is needed
Without retrocausality, all settings share one hidden law for almost every past. The mechanism that gives the same state under every setting then has a self-consistent history for every reader, so no paradox event has positive probability. `reverse` proves this in full, and `needs` applies it to the non-retrocausal world.

I could not compile these files in this session, so the Lean is unchecked.

```lean
open MeasureTheory ProbabilityTheory

abbrev Settings (w : World) : Type := Fin w.sA × Fin w.sB

/-- A way of producing the hidden state, for a fixed past: one random state for each
pair of settings, with the law that the world prescribes. Any dependence between
the states for different settings is allowed. -/
structure Mechanism (w : World) (o : ℝ) : Type 1 where
  Ω : Type
  [ms : MeasurableSpace Ω]
  P : Measure Ω
  state : Settings w → Ω → ℝ
  state_meas : ∀ s, Measurable (state s)
  law : ∀ s, Measure.map (state s) P = w.hidden s.1 s.2 o

attribute [instance] Mechanism.ms

/-- A one-bit device choosing the settings from the hidden state. -/
def reader {σ : Type} (q : ℚ) (s s' : σ) (l : ℝ) : σ :=
  if l ≤ (q : ℝ) then s else s'

/-- The state produced under settings `s` makes the device choose `s`. -/
def SelfConsistent {w : World} {o : ℝ} (M : Mechanism w o)
    (g : ℝ → Settings w) (ω : M.Ω) (s : Settings w) : Prop :=
  g (M.state s ω) = s

/-- No self-consistent history exists. -/
def paradox {w : World} {o : ℝ} (M : Mechanism w o) (g : ℝ → Settings w) : Set M.Ω :=
  {ω | ∀ s, ¬ SelfConsistent M g ω s}

/-- At least two self-consistent histories exist. -/
def ambiguous {w : World} {o : ℝ} (M : Mechanism w o) (g : ℝ → Settings w) : Set M.Ω :=
  {ω | ∃ s s', s ≠ s' ∧ SelfConsistent M g ω s ∧ SelfConsistent M g ω s'}

def Result (w : World) : Prop :=
  ∃ s s' : Settings w, s ≠ s' ∧ (s.1 = s'.1 ∨ s.2 = s'.2) ∧
    ∃ (q : ℚ) (δ : ENNReal), 0 < δ ∧
      ∃ S : Set ℝ, MeasurableSet S ∧ 0 < w.past S ∧
        ∀ o ∈ S, Nonempty (Mechanism w o) ∧
          ∀ M : Mechanism w o, ∃ E : Set M.Ω, MeasurableSet E ∧ δ ≤ M.P E ∧
            E ⊆ paradox M (reader q s s') ∧ E ⊆ ambiguous M (reader q s' s)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN

NOTES:

**Match.** The bulleted core is faithful: s and s' differ on one wing, the threshold is rational, δ is uniform on a measurable non-null set of pasts, mechanisms exist, every mechanism has the event, and the same event serves both wirings. The surrounding claims go beyond Result.
- "Makes Price's remark … quantitative" is not supported. δ is only an unspecified positive number. It is not tied to any Bell violation, quantum state, signalling capacity or measure of retrocausal influence.
- "Retrocausality requires inaccessible hidden states" is not in Result. Result only says that self-consistent selection fails on a positive-probability event, in models that fix a response for every setting on one sample point. Price's accessibility is an epistemic matter, and nothing in Result models an agent's access.
- "Reading a retrocausal hidden state … forces paradoxical … loops" has no formal counterpart. Nothing in Result represents reading, feeding back, an event's location or a dynamics in which the loop is closed. `reader` is a function composed with the counterfactual family, and the world's own `choose` is silently discarded. The caveat about counterfactual models partly concedes this, but the title and conclusion do not carry it.
- The "Why the hypothesis is needed" section (a common-state mechanism, and the `reverse` and `needs` theorems) is extra content outside Result.
- The text also says the Lean was not compiled. That conflicts with the premise that it has been checked; I took the proof as checked.

**From wild.** Result restates Hypothesis.
- Unwrapped, Hypothesis says two kernels in a finite family differ on a non-null set. Result says some rational half-line separates them by a uniform gap on a non-null set, together with the bound P(Y ≤ q < X) ≥ F_Y(q) − F_X(q).
- The submission's own `reverse` argument gives the converse: no retrocausality implies a common-state mechanism, hence no such event. So Result is Hypothesis re-encoded, and "needed" here shows equivalence, not depth.
- On {Y ≤ q < X}, "paradox" and "ambiguity" follow immediately from the definitions of `reader` and `SelfConsistent`. The non-emptiness of mechanisms is the product measure.
- The physics is idle. The argument as described never uses `agrees`, `born`, `rho`, the effects, `respond`, `Spacelike` or `Precedes`, or Bell, local causality or free settings. It holds verbatim for any finite family of real Markov kernels, for example two coins with different biases. "Future" is not used in deriving the gap; it is only a label on the index.
- The worlds covered include the trivial 1-dimensional, single-outcome `mkW`, where the hidden state does nothing quantum. Result does not touch Bell correlations, the physical point of the hypothesis.
- The loop interpretation comes from the modelling choice that one ω fixes all counterfactual states.

**Novelty.** I ran three web searches and fetched the arXiv abstract pages for Price and for 1903.01349, the PDF of 2004.12921, and the SEP entry. I did not find this exact coupling/threshold formulation. The substance is known, and the remainder is a routine randomisation using the standard fact that distinct laws have a uniform disagreement bound under every coupling.
- "Equivalence of Grandfather and Information Antinomy Under Intervention", https://arxiv.org/abs/2004.12921 (PDF: https://arxiv.org/pdf/2004.12921). According to the search summary, a process function needs a unique fixed point for every intervention. Zero fixed points is the grandfather antinomy, two or more is the information antinomy, and the only single-party process function is a constant. For fixed ω, s ↦ M.state s ω is such a function, and a non-constant one fails under a two-valued intervention, with the exchanged wiring giving the other antinomy. I could not read the PDF text, so this rests on the search summary and the title.
- "Knowledge of Quantum Hidden Variables Enables Backwards-In-Time Signaling", https://arxiv.org/abs/1903.01349. Known hidden variables would let an observer signal into their own causal past. The abstract does not name retrocausal models.
- SEP, "Retrocausality in Quantum Mechanics", https://plato.stanford.edu/entries/qm-retrocausality/. It covers the bilking argument, Price's in-principle inaccessibility reply, Mellor's vicious loops and Berkovitz's causal loops. I read only a summary of the first 100,000 characters.
- Related: process-function work at https://arxiv.org/pdf/1611.05641, https://arxiv.org/pdf/2001.02511 and https://arxiv.org/pdf/2512.23599 (surfaced by the search, not opened); Price, https://arxiv.org/abs/1002.0906 (abstract does not mention accessibility or loops).

Verdict: not worth keeping.
