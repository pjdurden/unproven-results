# A Bell violation forces the hidden variable to depend on the settings by at least (|S|−2)/6

- Hypothesis: #2 Superdeterminism ([file](../../hypotheses/002-superdeterminism.md), [Lean](../../formal/H002.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [002-a-bell-violation-forces-the-hidden-variable-to-depend-on-the-try1.lean](002-a-bell-violation-forces-the-hidden-variable-to-depend-on-the-try1.lean)

## Result
Take any world that satisfies the superdeterminism hypothesis. It contains a Bell test and settings i, i′ (side A) and j, j′ (side B) whose CHSH value S = E(i,j) + E(i,j′) + E(i′,j) − E(i′,j′) satisfies |S| > 2. For that test there is also a measurable set s of hidden-variable values and a setting pair (k′,l′) taken from {i,i′} × {j,j′} such that

  |S| − 2 ≤ 6 · | P(λ ∈ s | i, j) − P(λ ∈ s | k′, l′) |.

The hypothesis only says that the hidden variable and the settings are "not independent". This result gives a size. The amount by which CHSH is exceeded sets a lower bound on how much the distribution of the hidden variable must change when the settings change. At the Tsirelson value 2√2, the probability of some event must shift by at least about 0.138. In the model from the frozen file (S = 2.8), it must shift by at least 0.133.

## How it follows from the hypothesis
1. **Local determinism.** The hypothesis gives measurable maps F and G with A = F(a, λ) and B = G(b, λ) almost everywhere. So the event {A = x, B = y, a = i, b = j} equals {F(i,λ) = x, G(j,λ) = y, a = i, b = j} up to a null set (`obs_ld`).
2. **Correlation as agreement.** Split the event {a = i, b = j} into four parts by the values of F(i,λ) and G(j,λ) (`four_split`, `agree_split`). This gives E(i,j) = 2·P(λ ∈ Agr(i,j) | i,j) − 1, where Agr(i,j) = {r | F(i,r) = G(j,r)} (`corr_agr`).
3. **CHSH bound for one fixed law.** Use the conditional law at the reference pair (i,j). Two set relations follow from logic on Booleans alone:
   - Agr(i,j) ∩ Agr(i,j′) ∩ Agr(i′,j) ⊆ Agr(i′,j′)
   - Agr(i′,j′) ⊆ Agr(i,j) ∪ Agr(i,j′) ∪ Agr(i′,j)

   Inclusion–exclusion and subadditivity of the measure (`tri_le`, `sub3_le`) then put the reference combination of agreement probabilities in [0, 2] (`chsh_ref`).
4. **Comparing laws.** Each actual correlation is computed under its own conditional law. It differs from its value under the reference law by 2·d_k, where d_k is the change in probability of one agreement set between (i,j) and the pair actually used. So |S| ≤ 2 + 2(|d₁| + |d₂| + |d₃|), and the largest |d_k| is at least (|S| − 2)/6 (`dep_bound`).
5. **Conclusion.** The hypothesis supplies a test with a CHSH violation, and that test is locally deterministic. Applying step 4 to it gives the Result (`main`).

## Why the hypothesis is needed
The counterexample is the world `mkWorld (fun _ => 0)` from the frozen file. It has the same quantum state, the same observables and the same statistics, including the CHSH value 2.8. The only difference is that the hidden variable is constant. Then P(λ ∈ s | setting pair) is the same for every pair (all 1 or all 0), so the right-hand side is 0 and Result fails (`needs`). A Bell violation together with quantum statistics is therefore not enough. Result needs the hypothesis's local deterministic dependence on λ.

```lean
open MeasureTheory

/-- Conditional probability `P(λ ∈ s | a = i, b = j)` that the hidden variable lies in `s`,
given the pair of settings. -/
def condLam {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (T : BellTest Ω μ) (s : Set ℝ)
    (i : Fin T.mA) (j : Fin T.mB) : ℝ :=
  μ.real {ω | T.lam ω ∈ s ∧ T.a ω = i ∧ T.b ω = j} / μ.real {ω | T.a ω = i ∧ T.b ω = j}

/-- The CHSH combination of the actual correlations. -/
def chsh {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (T : BellTest Ω μ)
    (i i' : Fin T.mA) (j j' : Fin T.mB) : ℝ :=
  corr T i j + corr T i j' + corr T i' j - corr T i' j'

def Result (w : World) : Prop :=
  ∃ e : w.Exp, ∃ (i i' : Fin (w.test e).mA) (j j' : Fin (w.test e).mB),
    2 < |chsh (w.test e) i i' j j'| ∧
    ∃ s : Set ℝ, MeasurableSet s ∧ ∃ (k' : Fin (w.test e).mA) (l' : Fin (w.test e).mB),
      (k' = i ∨ k' = i') ∧ (l' = j ∨ l' = j') ∧
      |chsh (w.test e) i i' j j'| - 2 ≤
        6 * |condLam (w.test e) s i j - condLam (w.test e) s k' l'|
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English describes Result accurately. Result picks some test e with |S| > 2 for some i, i′, j, j′, and then gives a measurable s and a pair (k′,l′) in {i,i′}×{j,j′} with |S| − 2 ≤ 6·|P(s|i,j) − P(s|k′,l′)|. That is what the English says. The two numerical examples check out: (2√2 − 2)/6 ≈ 0.138 at the Tsirelson value, and 0.8/6 ≈ 0.133 in the model with S = 2.8. The English adds nothing that Result doesn't state.
- **FROM_WILD.** The derivation uses only two pieces of the hypothesis: `LocalDeterministic` (outcomes are functions of the local setting and λ) and `BellViolation`. It never uses `FixedByInitialData` (the "initial data of the universe" part), `QuantumStatistics`, or `¬SettingIndependent`. Those are the parts that make the hypothesis superdeterministic rather than ordinary hidden-variable physics. What Result actually proves is the standard theorem "local determinism + CHSH violation ⇒ measurement dependence of a certain size". That is Bell/CHSH reasoning with the setting-independence assumption relaxed and quantified, so it holds for any locally deterministic model. The "Why the hypothesis is needed" counterexample confirms this: it works by making λ constant, which destroys local determinism. It has nothing to do with superdeterminism. Calling the hypothesis "superdeterminism" here is decoration.
- **NOVELTY.** This is Hall's relaxed CHSH bound. For deterministic local models, |S| ≤ 2 + 3M, where M = sup ∫|ρ(λ|x,y) − ρ(λ|x′,y′)| dλ is the L1 distance between the conditional laws of λ, i.e. twice the total-variation distance. Since sup over s of |P(s|·) − P(s|·)| is that total-variation distance, which equals M/2, Result's inequality |S| − 2 ≤ 6·TV = 3M is exactly Hall's bound. The only differences are that the sup is restricted to pairs involving (i,j) and it is stated as an existence claim. Hall also shows the bound is tight. Friedman–Guth–Hall–Kaiser–Gallicchio (2019) generalize it. A 2026 preprint writes it in the same (S − 2)/6 normalization; I saw that only in a search snippet and did not check the paper itself.
- **Verdict:** not worth keeping. It is a known 2010 result, and it rests on the ordinary local-hidden-variable part of the hypothesis, not the superdeterministic part.

Sources:
- [Hall 2010, arXiv:1007.5518](https://arxiv.org/abs/1007.5518)
- [Friedman et al. 2019, arXiv:1809.01307](https://arxiv.org/pdf/1809.01307)
- [MIT DSpace record, relaxed Bell inequalities](https://dspace.mit.edu/handle/1721.1/120708)
- [arXiv:2608.18886](https://arxiv.org/pdf/2608.18886)
