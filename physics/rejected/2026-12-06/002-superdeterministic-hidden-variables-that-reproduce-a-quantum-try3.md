# Superdeterministic hidden variables that reproduce a quantum Bell violation cannot be a function of the settings

- Hypothesis: #2 Superdeterminism ([file](../../hypotheses/002-superdeterminism.md), [Lean](../../formal/H002.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [002-superdeterministic-hidden-variables-that-reproduce-a-quantum-try3.lean](002-superdeterministic-hidden-variables-that-reproduce-a-quantum-try3.lean)

## Result
Take a world where, in every Bell test, each outcome is a local deterministic function of its local setting and the hidden variable, and the statistics are quantum. Suppose also that at least one test violates CHSH. Then in every test that violates CHSH, the hidden variable is not almost surely a function of the chosen pair of settings.

So the cheap form of superdeterminism cannot produce quantum Bell violations. In that form, the hidden variable just records which settings will be chosen. The hidden variable has to be correlated with the settings, but it must also carry real randomness that the settings do not fix. Without quantum statistics this conclusion fails. For example, take λ = (a, b), A = false and B = a ∧ b. This model is local deterministic and its λ is a function of the settings, yet it reaches |CHSH| = 4. The obstruction here is quantum no-signalling, acting inside a local deterministic model whose hidden variable depends on the settings.

## How it follows from the hypothesis
1. (`obs_det`) Suppose λ = k(a, b) almost surely. Local determinism gives A = F(a, λ) and B = G(b, λ). So A = f(a, b) and B = g(a, b) almost surely, and every conditional probability P(x, y | i, j) is exactly 0 or 1.
2. (`proj_add`, `bornNum_addQ/P`, `born_margQ/P`) The spectral projections satisfy proj O true + proj O false = 1, and the Born rule is additive in each factor. Together with QuantumStatistics, this gives no-signalling: P(x | i, j) = born(ψ, proj(O_A i) x, 1), which does not depend on j. The same holds for Bob.
3. (`bool_margA/B`, `bool_key`) A 0/1 marginal that does not depend on j forces f(i, j) = f(i, j'). Likewise g(i, j) = g(i', j). So each outcome depends only on its own local setting.
4. (`corr_formula`, `chsh_bool`) Each correlation becomes sgn f(i) · sgn g(j). Checking all 16 sign patterns gives |CHSH| ≤ 2, which contradicts the violation (`det_no_violation`, `hidden_not_settings`).
5. (`main`) Apply steps 1 to 4 to every violating test in the world. The hypothesis supplies a violating test.

## Why the hypothesis is needed
Take the world `mkWorld (fun _ => 0)`, built from the frozen file's model. It has the same quantum statistics and the same CHSH violation as the frozen model, but its hidden variable is the constant 0. A constant is trivially a function of the settings, so Result fails (`needs`). What breaks there is local determinism: a constant λ cannot fix the random outcomes. Local determinism, the violation and quantum statistics together force λ to carry more than the settings. The proof does not use the FixedByInitialData or ¬SettingIndependent clauses.

```lean
open MeasureTheory

/-- The hidden variable of a test is almost surely a function of the chosen settings. -/
def HiddenFromSettings {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (T : BellTest Ω μ) : Prop :=
  ∃ k : Fin T.mA × Fin T.mB → ℝ, ∀ᵐ ω ∂μ, T.lam ω = k (T.a ω, T.b ω)

/-- Bell violations occur, and in every violating test the hidden variable is not
a function of the settings. -/
def Result (w : World) : Prop :=
  (∃ e : w.Exp, BellViolation (w.test e)) ∧
  ∀ e : w.Exp, BellViolation (w.test e) → ¬ HiddenFromSettings (w.test e)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
**MATCH.** Lean only checks `Hypothesis → Result`. `Hypothesis` has four per-test clauses: LocalDeterministic, FixedByInitialData, QuantumStatistics and ¬SettingIndependent. The English "Result" section keeps only local determinism, quantum statistics and one violation. It drops FixedByInitialData and ¬SettingIndependent, so it states a stronger theorem than the one that was checked. The write-up says these clauses are "not used", but nothing verified here supports that. The English also adds unverified side claims: the λ=(a,b), A=false, B=a∧b example reaching |CHSH|=4, and "the obstruction is quantum no-signalling". The core content of `Result` itself is translated correctly: a violation exists, and every violating test has ¬HiddenFromSettings.

**FROM_WILD.** The wild part of superdeterminism is the clause that settings are not independent of λ, or that both are fixed by initial data. The proof uses neither, by its own admission. What is left is a standard argument:
1. If λ = k(a,b), local determinism makes the outcomes deterministic functions of (a,b), so every P(x,y|i,j) is 0 or 1.
2. Quantum statistics are no-signalling.
3. A deterministic no-signalling box is a product of local deterministic responses.
4. Such a box satisfies |CHSH| ≤ 2.

This is textbook no-signalling polytope geometry: in the CHSH scenario the deterministic vertices of the no-signalling polytope are exactly the 16 local deterministic points, and the 8 PR-box vertices are not deterministic. Quantum mechanics enters only through no-signalling, and the superdeterministic assumptions enter not at all. So the result follows from known mathematics plus modelling assumptions. The hypothesis is decorative.

The physics is also weak. "λ is literally a function of (a,b)" is a straw man that no superdeterminist proposes. Hossenfelder–Palmer's λ is a high-dimensional state, not a label for the settings. Also, setting dependence does not require λ to be a function of the settings. The `mkWorld tag` model already has λ carrying more than the settings.

**NOVELTY.** The theorem amounts to "deterministic plus no-signalling implies local, so CHSH ≤ 2". This is standard. Hall's work on measurement-dependence models also treats deterministic no-signalling models and the CHSH bound of 2 in exactly this setting. I found nothing that makes the "superdeterminism" framing add content.

Sources:
- [arXiv:2011.08284](https://arxiv.org/pdf/2011.08284) / [ar5iv](https://ar5iv.labs.arxiv.org/html/2011.08284): the 16 local vertices of the CHSH no-signalling polytope are exactly the local deterministic points.
- [arXiv:1402.2850](https://arxiv.org/pdf/1402.2850): the extreme points of the no-signalling set are the deterministic points plus PR boxes, and the local set is no-signalling plus CHSH.
- [arXiv:1007.5518](https://web3.arxiv.org/pdf/1007.5518): Hall's bound for deterministic no-signalling models (I=S=0 gives Bell-CHSH = 2).
- [arXiv:1812.06057](https://arxiv.org/pdf/1812.06057), [arXiv:1312.0636](https://arxiv.org/abs/1312.0636v1), [arXiv:1006.3680](https://arxiv.org/pdf/1006.3680v1), [PMC10822711](https://www.ncbi.nlm.nih.gov/pmc/articles/PMC10822711/), [arXiv:2104.10700](https://arxiv.org/pdf/2104.10700): background on no-signalling faces, measurement dependence and freedom of choice.

Verdict: discard.
