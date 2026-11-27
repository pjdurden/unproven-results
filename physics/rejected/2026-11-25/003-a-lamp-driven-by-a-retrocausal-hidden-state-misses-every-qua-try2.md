# A lamp driven by a retrocausal hidden state misses every quantum description by an error at least linear in its efficiency

- Hypothesis: #3 Retrocausality ([file](../../hypotheses/003-retrocausality.md), [Lean](../../formal/H003.lean))
- Date: 2026-11-25
- Status: REJECTED
- Lean: [003-a-lamp-driven-by-a-retrocausal-hidden-state-misses-every-qua-try2.lean](003-a-lamp-driven-by-a-retrocausal-hidden-state-misses-every-qua-try2.lean)

## Result

Fit one wing's instrument with a lamp. Outcomes x and y are produced exactly as before. In addition, when the pair (past, hidden state) lies in a measurable region D, the lamp lights with probability ε. Otherwise it stays dark.

There is a wing, a region D and a constant δ > 0 such that:

1. **Zero efficiency.** If settings are independent of the past and every setting pair has positive probability, the statistics at ε = 0 (outcomes plus lamp) have an exact quantum model, with the lamp being part of that wing's measurement.
2. **Any efficiency.** For every ε in [0,1] and every bipartite quantum model, of any finite dimensions, with any state and any local measurements (lamp included), some setting pair and outcome has a probability missed by at least δε.

D and δ are fixed before ε and before the quantum model. The second clause assumes neither local causality nor free settings. So the agreement with quantum theory cannot survive even arbitrarily faint local access to the hidden state: approximate quantum models are excluded too. This concerns the lamp as modelled, meaning the laws of the past, hidden state and outcomes are kept when it is added.

## How it follows from the hypothesis

1. Form the joint law J(a,b) of past and hidden state. If two such laws agreed, the hidden laws would agree for almost every past. The hypothesis therefore gives two setting pairs, differing on one wing, with different J.
2. Two different finite measures differ on some measurable D. The lamp is placed on the wing whose setting was held fixed.
3. Summing over x and y, the outcome chances add to 1, so the lamp's total lighting probability is exactly ε J(a,b)(D). For ε > 0 this changes with the distant setting.
4. Bilinearity of the Born rule and completeness of the distant measurement show that in every quantum model this total does not depend on the distant setting.
5. If all cells were matched to better than δε, summing the errors over both settings would give ε|ΔJ(D)| ≤ 2Nδε, where N is the number of outcome pairs. With δ = |ΔJ(D)|/(2N+1), this is a contradiction.
6. At ε = 0, free settings cancel from the agreement condition, giving each probability as the positive part of a Born value. The positive parts and the Born values both sum to 1, so they coincide. This yields the exact quantum model.

## Why the hypothesis is needed

`needs` takes the non-retrocausal world in which the hidden state is always 0. For every D, the lamp at ε = 1 is then either always on or always off. An explicit one-dimensional quantum model reproduces it with zero error on either wing, so no positive δ exists.

Compilation status: the reported errors were all in `toyA` and `toyB`, and both are repaired below. The unused fallback tactics were also removed. I had no compiler here to rerun this revision.

```lean
open MeasureTheory ProbabilityTheory
open scoped ComplexOrder

/-- A bipartite quantum model of arbitrary finite dimensions, with settings `S`, `T`
and outcomes `X`, `Y`. -/
structure QModel (S T X Y : Type) [Fintype X] [Fintype Y] : Type where
  dA : ℕ
  dB : ℕ
  rho : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ
  rho_pos : rho.PosSemidef
  rho_trace : rho.trace = 1
  E : S → X → Matrix (Fin dA) (Fin dA) ℂ
  F : T → Y → Matrix (Fin dB) (Fin dB) ℂ
  E_pos : ∀ a x, (E a x).PosSemidef
  F_pos : ∀ b y, (F b y).PosSemidef
  E_sum : ∀ a, ∑ x, E a x = 1
  F_sum : ∀ b, ∑ y, F b y = 1

/-- Born probability in a quantum model. -/
def QModel.prob {S T X Y : Type} [Fintype X] [Fintype Y] (Q : QModel S T X Y)
    (a : S) (b : T) (x : X) (y : Y) : ℝ :=
  born Q.rho (Q.E a x) (Q.F b y)

/-- Chance that the lamp is lit (`true`) or dark (`false`), given past and hidden state. -/
def lamp (ε : ENNReal) (D : Set (ℝ × ℝ)) : Bool → ℝ × ℝ → ENNReal
  | true => fun z => D.indicator (fun _ => ε) z
  | false => fun z => 1 - D.indicator (fun _ => ε) z

/-- Probability of outcomes `x`, `y` and lamp state `c` when the settings are `a`, `b`. -/
def stat (w : World) (ε : ENNReal) (D : Set (ℝ × ℝ)) (a : Fin w.sA) (b : Fin w.sB)
    (x : Fin w.kA) (y : Fin w.kB) (c : Bool) : ℝ :=
  (∫⁻ o, ∫⁻ l, w.respond l a b (x, y) * lamp ε D c (o, l) ∂(w.hidden a b o) ∂w.past).toReal

/-- Settings are independent of the past and every pair of settings can occur. -/
def FullyFree (w : World) : Prop :=
  ∃ q : PMF (Fin w.sA × Fin w.sB), (∀ s, q s ≠ 0) ∧ ∀ᵐ o ∂w.past, w.choose o = q

/-- On one of the wings there is a lamp, driven by past and hidden state, that is exactly
quantum at zero efficiency (for free settings), and that misses every quantum model
by at least `δ` times its efficiency. -/
def Result (w : World) : Prop :=
  (∃ D : Set (ℝ × ℝ), MeasurableSet D ∧ ∃ δ : ℝ, 0 < δ ∧
    (FullyFree w →
      ∃ Q : QModel (Fin w.sA) (Fin w.sB) (Fin w.kA) (Fin w.kB × Bool),
        ∀ a b x y c, stat w 0 D a b x y c = Q.prob a b x (y, c)) ∧
    ∀ ε : ENNReal, ε ≤ 1 →
      ∀ Q : QModel (Fin w.sA) (Fin w.sB) (Fin w.kA) (Fin w.kB × Bool),
        ∃ a b x y c, δ * ε.toReal ≤ |stat w ε D a b x y c - Q.prob a b x (y, c)|) ∨
  (∃ D : Set (ℝ × ℝ), MeasurableSet D ∧ ∃ δ : ℝ, 0 < δ ∧
    (FullyFree w →
      ∃ Q : QModel (Fin w.sA) (Fin w.sB) (Fin w.kA × Bool) (Fin w.kB),
        ∀ a b x y c, stat w 0 D a b x y c = Q.prob a b (x, c) y) ∧
    ∀ ε : ENNReal, ε ≤ 1 →
      ∀ Q : QModel (Fin w.sA) (Fin w.sB) (Fin w.kA × Bool) (Fin w.kB),
        ∃ a b x y c, δ * ε.toReal ≤ |stat w ε D a b x y c - Q.prob a b (x, c) y|)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**MATCH.** The two numbered clauses (zero efficiency, any efficiency) track the Lean, including the order of quantifiers. The surrounding prose claims more than Result.
- **"Local access to the hidden state" is not what is proved.** The lamp is driven by D ⊆ ℝ×ℝ, which is a region of (complete past, hidden state) pairs. An indicator of the hidden state alone need not work. The setting-dependent part can cancel after averaging over the past: let o be a fair bit, with l = o for setting a and l = 1−o for setting a′. The law of l is then the same for both, so a detector that reads only l gains no setting-dependence. Only joint access to the past and l works. The past is modelled as global, with no location in spacetime.
- **"Agreement with quantum theory cannot survive" is too strong.** Clause 1 (exact agreement at ε = 0) is proved only under FullyFree. Clause 2 has no free-settings hypothesis, so for non-free worlds there may be no agreement to lose.
- **`stat` is counterfactual, and the English does not say so.** It averages hidden(a,b) over the unconditioned past, ignoring `choose`. With non-free settings it is not the observed frequency given (a,b). Setting pairs with probability zero are also allowed, and `agrees` is vacuous for them. The violation in clause 2 can therefore lie wholly in settings that never occur. `mkW`, used in `sat`, is such a case: setting (1,0) has probability 0.
- "Every quantum description" in the title means bipartite tensor-product models of finite dimension with a fixed state. The body does say this.

**FROM_WILD.** The hypothesis is used, and `needs` shows it cannot simply be dropped. But the use is close to a restatement.
- The Hypothesis says the law of l given o differs between two settings. This is equivalent to some D having J(a,b)(D) ≠ J(a′,b)(D).
- The lamp is defined to have lighting probability ε·J(a,b)(D). Its marginal therefore depends on the far setting by definition.
- The rest is no-signalling for product effects, a textbook fact, plus the triangle inequality and a count of cells. "Linear in ε" is just the lamp's definition, and δ is |ΔJ(D)| divided by a number.
- Clause 2 does not use the retrocausal content. `Precedes`, `Spacelike`, `agrees`, the Born form of the original statistics and the response functions (beyond summing to 1) play no part. Any variable whose law depends on the remote setting gives the same conclusion, including ordinary forward or superluminal influence. Nothing depends on effect preceding cause.
- Clause 1 does not use the Hypothesis. It is `agrees` with a factor cancelled, plus a lamp that is always off.
- The modelling assumption carries the physics. A non-disturbing readout that keeps all the laws fixed is added by hand, and retrocausal proposals deny exactly that. The result is a conditional about a device those theories exclude.

**NOVELTY.** I did not find this exact "δε lamp" formulation. The underlying statement is standard: a setting-dependent hidden state must be inaccessible, or no-signalling, and hence quantum theory, fails. The quantitative version is a routine corollary. I relied on search summaries and one abstract. I did not read the papers in full, and the PDF of 1508.01140 could not be read.

Searches covered:
- retrocausal hidden state, access and signalling
- partial or noisy readout of λ with an ε bound
- non-equilibrium retrocausal and superdeterministic signalling
- bilking and epistemic access

Sources:
- [SEP, Retrocausality in Quantum Mechanics](https://plato.stanford.edu/entries/qm-retrocausality/): bilking is avoided because we lack, in principle, epistemic access to the setting-correlated hidden variables.
- [Why entanglement?, arXiv:2212.06986](https://arxiv.org/pdf/2212.06986): search summary only; retrocausality without retrosignalling needs "black boxes" that observers cannot fully see into. This is the closest conceptual match.
- [Sen, arXiv:1803.06458](https://arxiv.org/abs/1803.06458): abstract checked. A local retrocausal model generally violates no-signalling in non-equilibrium. This is a related mechanism (altered hidden distribution), not a readout.
- [Sen and Valentini, arXiv:2003.11989](https://arxiv.org/pdf/2003.11989): non-equilibrium and signalling in superdeterministic models.
- [arXiv:2003.12195](https://arxiv.org/pdf/2003.12195): the companion paper on conspiracy and fine-tuning for marginal no-signalling.
- [Almada et al., arXiv:1510.03706](https://arxiv.org/abs/1510.03706v1) and [arXiv:1506.08925](https://arxiv.org/pdf/1506.08925): setting-dependent λ, no-signalling and fine-tuning.
