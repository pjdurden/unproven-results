# Superdeterminism forces the hidden variable's predicted agreement to shift with the settings by at least half the CHSH excess

- Hypothesis: #2 Superdeterminism ([file](../../hypotheses/002-superdeterminism.md), [Lean](../../formal/H002.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [002-superdeterminism-forces-the-hidden-variable-s-predicted-agre-try2.lean](002-superdeterminism-forces-the-hidden-variable-s-predicted-agre-try2.lean)

## Result

Take any Bell test in a superdeterministic world. Let F(i, λ) and G(j, λ) be measurable functions that give the outcomes almost surely. For a pair of settings (i, j), the **agreement probability** is the ensemble probability that the hidden variable predicts the same outcome on both sides, F(i, λ) = G(j, λ). There are two versions of it:

- the unconditional agreement probability;
- the agreement probability conditioned on (i, j) actually being chosen.

The **shift** δ(i, j) is the conditional version minus the unconditional one.

The Result says there is a test, a local deterministic description (F, G) of it, and four settings i, i', j, j' with two properties:

1. The observed CHSH value S satisfies |S| > 2.
2. |δ(i,j)| + |δ(i,j')| + |δ(i',j)| + |δ(i',j')| ≥ (|S| − 2) / 2.

So the dependence of λ on the settings cannot sit only in parts of λ that have no effect on the outcomes. It must appear in λ's own prediction of whether the two outcomes agree, at the settings being tested. The total size of that shift is at least half of the CHSH excess.

## How it follows from the hypothesis

1. `corr_expand`: E(i,j) = P(tt) − P(tf) − P(ft) + P(ff), where P(xy) is the observed probability of outcomes x, y at settings (i, j).
2. `obs_rep`: Local determinism gives A = F(a, λ) and B = G(b, λ) almost surely. So on the event a = i, b = j, each observed outcome event is almost surely equal to {F(i,λ) = x, G(j,λ) = y}.
3. `corr_rep`: The agreement event (restricted to a = i, b = j) splits into the tt and ff events. The setting event {a = i, b = j} splits into the tf, ft and agreement events. Both splits are disjoint and measurable. Together with `settings_pos` they give E(i,j) = 2·P(agree at (i,j) | a=i, b=j) − 1.
4. `bell_agree`: This step uses two Boolean facts. If x' = y', then x = y, x = y' or x' = y. Conversely, x = y, x = y' and x' = y together force x' = y'. Applying these to measures and to complements gives 0 ≤ p(i,j) + p(i,j') + p(i',j) − p(i',j') ≤ 2 for the unconditional agreement probabilities p.
5. `alg2` / `chsh_bound`: Write each conditional agreement probability as p plus its shift. Then S = 2(the p combination) − 2 + 2(signed sum of shifts), so |S| ≤ 2 + 2·Σ|δ|.
6. `main`: The hypothesis supplies a test e with a CHSH violation. Local determinism for that same e supplies F and G. Steps 1 to 5 applied to that test give the Result.

## Why the hypothesis is needed

The Result asserts that some Bell test has a local deterministic description and that the same test violates CHSH. A world with no Bell tests has neither; this is the counter-world `wEmpty` used in `needs`. Ordinary quantum mechanics without hidden variables gives no local deterministic description either.

The argument depends on the wild parts of the hypothesis:
- local determinism, which supplies F and G;
- the Bell violation, which makes the lower bound positive.

Under measurement independence every shift would be zero, because each agreement event has the form {λ ∈ s}. Measurement independence together with local determinism would then force |S| ≤ 2. So the proof derives setting dependence, with a lower bound on its size, from the other clauses. It never uses the hypothesis's separate ¬SettingIndependent clause.

```lean
open MeasureTheory

section ResultDefs
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

/-- CHSH combination of the actual correlations. -/
def chsh (T : BellTest Ω μ) (i i' : Fin T.mA) (j j' : Fin T.mB) : ℝ :=
  corr T i j + corr T i j' + corr T i' j - corr T i' j'

/-- Probability that the hidden variable predicts agreeing outcomes at settings `(i, j)`. -/
def agree (T : BellTest Ω μ) (F : Fin T.mA × ℝ → Bool) (G : Fin T.mB × ℝ → Bool)
    (i : Fin T.mA) (j : Fin T.mB) : ℝ :=
  μ.real {ω | F (i, T.lam ω) = G (j, T.lam ω)}

/-- The same probability, conditioned on the settings `(i, j)` being chosen. -/
def agreeGiven (T : BellTest Ω μ) (F : Fin T.mA × ℝ → Bool) (G : Fin T.mB × ℝ → Bool)
    (i : Fin T.mA) (j : Fin T.mB) : ℝ :=
  μ.real {ω | F (i, T.lam ω) = G (j, T.lam ω) ∧ T.a ω = i ∧ T.b ω = j} /
    μ.real {ω | T.a ω = i ∧ T.b ω = j}

/-- Setting-induced shift of the predicted agreement probability. -/
def shift (T : BellTest Ω μ) (F : Fin T.mA × ℝ → Bool) (G : Fin T.mB × ℝ → Bool)
    (i : Fin T.mA) (j : Fin T.mB) : ℝ :=
  agreeGiven T F G i j - agree T F G i j

end ResultDefs

def Result (w : World) : Prop :=
  ∃ e : w.Exp, ∃ (F : Fin (w.test e).mA × ℝ → Bool) (G : Fin (w.test e).mB × ℝ → Bool),
    Measurable F ∧ Measurable G ∧
    (∀ᵐ ω ∂w.μ, (w.test e).A ω = F ((w.test e).a ω, (w.test e).lam ω)) ∧
    (∀ᵐ ω ∂w.μ, (w.test e).B ω = G ((w.test e).b ω, (w.test e).lam ω)) ∧
    ∃ (i i' : Fin (w.test e).mA) (j j' : Fin (w.test e).mB),
      2 < |chsh (w.test e) i i' j j'| ∧
      (|chsh (w.test e) i i' j j'| - 2) / 2 ≤
        |shift (w.test e) F G i j| + |shift (w.test e) F G i j'| +
          |shift (w.test e) F G i' j| + |shift (w.test e) F G i' j'|
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The "Result" section of the English describes the Lean statement correctly. There is a test, measurable F and G that give the outcomes almost surely, and four settings with |S| > 2 and Σ|δ| ≥ (|S|−2)/2. The four shifts are taken at (i,j), (i,j'), (i',j) and (i',j'), and each is the conditional agreement probability minus the unconditional one. One small issue: the opening line ("Take any Bell test… Let F, G be…") sounds universal, while the Lean statement is existential. The "Result says there is a test…" paragraph puts it right, so I counted it as a match. The claim that the proof never uses the ¬SettingIndependent clause is also correct.
- **FROM_WILD: NO.** The core implication is the standard CHSH derivation for local deterministic models with a correction term for measurement dependence. If each conditional agreement probability is written as p + δ, then |S| ≤ 2 + 2Σ|δ|. That is known mathematics, essentially the contrapositive of Bell's theorem stated with a number attached. The hypothesis only supplies the inputs: F and G from LocalDeterministic, and a test with |S| > 2 from BellViolation. That is an instantiation. The only "wild" content, that settings depend on λ, is the conclusion of Bell's theorem; it is not used as a premise. FixedByInitialData, QuantumStatistics and ¬SettingIndependent play no role. The only new piece is the choice of measure, shifts in the predicted agreement probability, and it is a mild variant of known measurement-dependence measures.
- **NOVELTY: KNOWN.** I ran one web search ("measurement dependence CHSH bound deterministic model relaxing measurement independence Hall 2010 Barrett Gisin"). Relaxed CHSH bounds that trade the size of a violation against the amount of measurement dependence are established results:
  - Hall 2010 (PRL 105, 250404) gives a local deterministic model of the singlet correlations and bounds that link the CHSH value to a measurement-dependence measure. It also reports that the maximum CHSH violation costs about one third of measurement independence.
  - Friedman, Guth, Hall, Kaiser and Gallicchio 2019 (PRA 99, 012121) give tight relaxed CHSH inequalities for arbitrary measurement dependence on each side.
  - The search did not turn up Barrett & Gisin 2011, and I did not check it.
  - I found no paper stating the exact "agreement-shift ≥ (|S|−2)/2" form. It is a direct corollary of the per-setting-pair decomposition, so it would not count as new.
- **Verdict.** Not worth keeping as a result driven by the hypothesis. It is a correctly formalised and correctly described quantitative restatement of Bell/CHSH with measurement dependence.

Sources:
- [Hall 2010, arXiv:1007.5518](https://www.arxiv.org/abs/1007.5518)
- [Friedman et al. 2019, arXiv:1809.01307](https://arxiv.org/pdf/1809.01307)
- [Relaxed Bell inequalities with arbitrary measurement dependence for each observer (MIT DSpace)](https://dspace.mit.edu/entities/publication/32261423-a6e2-40e4-a45e-5b94626ce458)
- [arXiv:2307.07655](https://arxiv.org/html/2307.07655v2)
