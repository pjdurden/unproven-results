# Superdeterministic setting dependence is invisible from either wing alone

- Hypothesis: #2 Superdeterminism ([file](../../hypotheses/002-superdeterminism.md), [Lean](../../formal/H002.lean))
- Date: 2026-11-29
- Status: REJECTED
- Lean: [002-superdeterministic-setting-dependence-is-invisible-from-eith-try3.lean](002-superdeterministic-setting-dependence-is-invisible-from-eith-try3.lean)

## Result

Take any world that satisfies the hypothesis and any Bell test in it. Let F be any rule that gives Alice's outcome almost surely as F(setting, λ), where λ is the hidden variable. Fix Alice's setting i and outcome x, and look at the hidden-variable event "F(i, λ) = x". Its probability given any setting pair (i, j) is exactly the Born marginal ⟨ψ, (P_i^x ⊗ 1) ψ⟩ / ⟨ψ, ψ⟩. So it does not depend on Bob's setting j at all. Bob's side behaves the same way: for any rule G with B = G(b, λ) almost surely, P(G(j, λ) = y | i, j) = ⟨ψ, (1 ⊗ Q_j^y) ψ⟩ / ⟨ψ, ψ⟩ for every i.

Even so, every test has a hidden-variable event S and a setting pair (i, j) with P(λ ∈ S | i, j) ≠ P(λ ∈ S). So the setting dependence that superdeterminism needs is real. But the hidden-variable events that fix each wing's outcome at its own setting cannot detect it. The correlation with the settings has to be tuned so that neither side can see it on its own.

## How it follows from the hypothesis

1. `proj_add`: for any ±1 observable O, proj O true + proj O false = 1. The lemmas `bornNum_addQ`, `bornNum_addP`, `born_addQ` and `born_addP` show that the Born functional is additive in each tensor factor.
2. `obs_margA`, `obs_margB`: the measure is additive on the disjoint events {B = true} and {B = false} (and likewise for A). So summing the actual joint statistics over the far outcome gives the one-sided frequency P(A = x, a = i, b = j) / P(a = i, b = j).
3. `QuantumStatistics` turns each joint frequency into a Born probability. By step 1 their sum is born ψ (P_i^x) 1, which does not depend on j. Bob's side works the same way.
4. `aeA`, `aeB`: `LocalDeterministic` gives A = F(a, λ) almost everywhere. So on the event a = i, the outcome event {A = x} and the hidden-variable event {F(i, λ) = x} differ only by a null set. Their measures agree, so the conditional probability of the λ-event equals the Born marginal (`maskA`, `maskB`).
5. `dep`: `¬ SettingIndependent` gives a measurable S and a pair (i, j) with P(λ ∈ S, i, j) ≠ P(λ ∈ S)·P(i, j). Every setting pair has positive probability (`settings_pos`, and the measure is finite). Dividing by P(i, j) shows that the conditional probability P(λ ∈ S | i, j) differs from the unconditional one.

## Why the hypothesis is needed

The masking part needs two clauses together. Reproducing quantum statistics is what makes each one-sided marginal ignore the far setting. Local determinism is what lets that statement move from outcomes onto events of the hidden variable. The setting-dependence part is the superdeterministic correlation itself.

In the world `mkWorld (fun _ => 0)` the hidden variable is constant. So every λ-event has the same conditional probability under every setting pair (`const_indep`, `condConst`). The third clause fails there, so the Result fails.

```lean
open MeasureTheory

/-- Probability that the hidden variable lies in `S`, given the setting pair `(i, j)`. -/
def condLam {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (T : BellTest Ω μ) (S : Set ℝ)
    (i : Fin T.mA) (j : Fin T.mB) : ℝ :=
  μ.real {ω | T.lam ω ∈ S ∧ T.a ω = i ∧ T.b ω = j} / μ.real {ω | T.a ω = i ∧ T.b ω = j}

/-- Born marginal of Alice: `⟨ψ, (P_i^x ⊗ 1) ψ⟩ / ⟨ψ, ψ⟩`. -/
def bornA {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (T : BellTest Ω μ)
    (i : Fin T.mA) (x : Bool) : ℝ :=
  born T.ψ (proj (T.OA i) x) 1

/-- Born marginal of Bob: `⟨ψ, (1 ⊗ Q_j^y) ψ⟩ / ⟨ψ, ψ⟩`. -/
def bornB {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (T : BellTest Ω μ)
    (j : Fin T.mB) (y : Bool) : ℝ :=
  born T.ψ 1 (proj (T.OB j) y)

/-- Each wing's hidden-variable response events have Born probabilities that ignore the far
setting, while some hidden-variable event does depend on the settings. -/
def Result (w : World) : Prop :=
  (∀ (e : w.Exp) (F : Fin (w.test e).mA × ℝ → Bool), Measurable F →
    (∀ᵐ ω ∂w.μ, (w.test e).A ω = F ((w.test e).a ω, (w.test e).lam ω)) →
    ∀ i j x, condLam (w.test e) {r | F (i, r) = x} i j = bornA (w.test e) i x) ∧
  (∀ (e : w.Exp) (G : Fin (w.test e).mB × ℝ → Bool), Measurable G →
    (∀ᵐ ω ∂w.μ, (w.test e).B ω = G ((w.test e).b ω, (w.test e).lam ω)) →
    ∀ i j y, condLam (w.test e) {r | G (j, r) = y} i j = bornB (w.test e) j y) ∧
  (∀ e : w.Exp, ∃ S : Set ℝ, MeasurableSet S ∧ ∃ i j,
    condLam (w.test e) S i j ≠ w.μ.real {ω | (w.test e).lam ω ∈ S})
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English matches the formal Result in substance:
  - Clauses 1 and 2 say that for every rule F (or G) that gives an outcome almost surely, condLam({F(i,·)=x} | i, j) equals the Born marginal for every j. Bob's side is the same.
  - Clause 3 says some setting-conditioned probability of λ differs from the unconditional one.
  - The commentary goes further than the theorem in two places. "Cannot detect it" only covers the event F(i,λ)=x conditioned on Alice's own setting i. Nothing is said about F(i,λ) conditioned on (i', j) with i' ≠ i. "Has to be tuned" is interpretation, not something the theorem states. Neither changes the formal claim.
- **FROM_WILD.** The superdeterministic part of the hypothesis is not what drives this.
  - The masking clauses come from known mathematics plus modelling assumptions. Quantum marginals are no-signalling, because Born probabilities add up over the far party's projectors. Local determinism then moves the outcome event {A = x} onto the λ-event {F(a,λ) = x}, since they agree almost everywhere on {a = i}.
  - Setting dependence (¬SettingIndependent) plays no part in clauses 1 and 2. They would hold just as well for any locally deterministic model that reproduces quantum statistics.
  - Clause 3 is ¬SettingIndependent restated, divided by P(i,j) > 0. It is a direct restatement of a conjunct of the hypothesis.
  - The countermodel (constant λ) only shows that clause 3 needs that conjunct. That is circular.
  - So the result is "no-signalling plus a restated hypothesis", not a consequence of superdeterminism.
- **NOVELTY.** This is known.
  - It is standard that models with measurement dependence (superdeterministic models) which reproduce quantum statistics must be no-signalling. Hall's 2010 model of the singlet relaxes measurement independence and is stated to be "deterministic, no-signalling", with the dependence measured by distances between the setting-conditioned distributions of λ.
  - Friedman, Guth, Hall, Kaiser and Gallicchio (2018) give a more general relaxed Bell inequality allowing arbitrary measurement dependence for each observer.
  - That outcomes are blind to the far setting is Jarrett's parameter independence, which together with outcome independence makes up Bell locality (Jarrett 1984, standard textbook material).
  - The specific wording "the dependence is invisible from either wing alone" is a trivial corollary of these.
  - Search: "measurement dependence hidden variable model no-signalling marginals Hall relaxing measurement independence singlet".
- **Verdict:** not worth keeping.

Sources:
- [Hall 2010, arXiv:1007.5518](https://www.arxiv.org/abs/1007.5518)
- [Hall 2010, PRL 105, 250404](https://dx.doi.org/10.1103%2FPhysRevLett.105.250404)
- [Friedman, Guth, Hall, Kaiser, Gallicchio 2018, arXiv:1809.01307](https://arxiv.org/pdf/1809.01307)
- [Optimal free will on one side, arXiv:1204.3835](https://arxiv.org/pdf/1204.3835)
- [Tests of hidden variable models by relaxing measurement independence, arXiv:1804.06452](https://arxiv.org/pdf/1804.06452)
