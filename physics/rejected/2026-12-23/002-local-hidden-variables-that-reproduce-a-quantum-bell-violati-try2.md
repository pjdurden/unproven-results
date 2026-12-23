# Local hidden variables that reproduce a quantum Bell violation must have a law that shifts with the settings by at least (S_Q − 2)/6

- Hypothesis: #2 Superdeterminism ([file](../../hypotheses/002-superdeterminism.md), [Lean](../../formal/H002.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [002-local-hidden-variables-that-reproduce-a-quantum-bell-violati-try2.lean](002-local-hidden-variables-that-reproduce-a-quantum-bell-violati-try2.lean)

## Result

Suppose a world satisfies the hypothesis. Then some Bell test in it has CHSH settings i, i', j, j' whose Born-rule CHSH value S_Q has |S_Q| > 2. For that test there is also a setting pair (p, q) and a measurable set s of hidden-variable values such that

|P(λ ∈ s | a = p, b = q) − P(λ ∈ s | a = i, b = j)| ≥ (|S_Q| − 2)/6.

The hypothesis only says that the hidden variable and the settings are "not independent", which allows the dependence to be arbitrarily small. This result gives a lower bound on how much it must be. The quantum prediction of the test fixes a minimum change in the law of the hidden variable when the settings change. The set s is not arbitrary: it is the set of λ on which the two predetermined local outcomes agree. For a test at the Tsirelson value 2√2, the bound is (2√2 − 2)/6 ≈ 0.138.

## How it follows from the hypothesis

1. **Correlations through the hidden variable (`corrAgree`).** Local determinism gives response functions F and G with A = F(a, λ) and B = G(b, λ) almost surely. Let s_pq = {r | F(p, r) = G(q, r)}. Write each probability as the integral of an indicator. The integrands agree pointwise almost everywhere (`linFour`). This gives E(p, q) = 2 P(λ ∈ s_pq | p, q) − 1.
2. **Bell bound for one fixed ensemble (`boundFive`, `bellRef`).** Evaluate the four sets s_ij, s_ij', s_i'j, s_i'j' under the single conditional law of λ given (i, j). Pointwise, the indicator combination [x=y] + [x=y'] + [x'=y] − [x'=y'] − 1 is ±1 for every assignment of four bits. Integrating and dividing by P(a = i, b = j) > 0 gives |r₁ + r₂ + r₃ − r₄ − 1| ≤ 1. Here r_k is the probability of the k-th set under the (i, j) law.
3. **Comparing with the actual statistics (`chshArith`, `settingShift`).** By step 1 the observed CHSH value is 2(c₁ + c₂ + c₃ − c₄) − 2, where c_k uses the law at the k-th setting pair. Also c₁ = r₁. Suppose all three differences |c_k − r_k| were below (|CHSH| − 2)/6. Step 2 would then give |CHSH| < |CHSH|, which is impossible. So one of the three pairs, with its set s, meets the bound.
4. **Quantum statistics and Bell violation (`main`).** Quantum statistics make every observed correlation equal to its Born-rule value, so the observed CHSH equals S_Q. The Bell-violation clause gives a test with |S_Q| > 2.

## Why the hypothesis is needed

`needs` uses the model world in which λ is constant. It has the same outcomes, the same quantum statistics and the same Bell violation as the satisfying model. But λ is constant, so P(λ ∈ s | p, q) is 1 or 0 whatever the settings are, every difference is 0, and the bound fails. What is missing there is a local deterministic account of the outcomes. Without it, quantum statistics and a Bell violation force no shift in the hidden variable's law. The lower bound comes from local deterministic hidden variables reproducing the quantum violation, which is the superdeterministic content.

```lean
open MeasureTheory

/-- Conditional probability that the hidden variable lies in `s`, given the settings `(i, j)`. -/
def condLam {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (T : BellTest Ω μ) (s : Set ℝ)
    (i : Fin T.mA) (j : Fin T.mB) : ℝ :=
  μ.real {ω | T.lam ω ∈ s ∧ T.a ω = i ∧ T.b ω = j} / μ.real {ω | T.a ω = i ∧ T.b ω = j}

/-- Correlation `E(i, j)` predicted by the Born rule for the test's quantum description. -/
def bornCorr {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (T : BellTest Ω μ)
    (i : Fin T.mA) (j : Fin T.mB) : ℝ :=
  ∑ x : Bool, ∑ y : Bool, sgn x * sgn y * born T.ψ (proj (T.OA i) x) (proj (T.OB j) y)

/-- CHSH combination predicted by quantum mechanics. -/
def bornCHSH {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (T : BellTest Ω μ)
    (i i' : Fin T.mA) (j j' : Fin T.mB) : ℝ :=
  bornCorr T i j + bornCorr T i j' + bornCorr T i' j - bornCorr T i' j'

/-- Some test has a quantum CHSH value beyond 2, and the law of its hidden variable shifts
between two setting pairs by at least one sixth of the quantum excess over 2. -/
def Result (w : World) : Prop :=
  ∃ e : w.Exp, ∃ (i i' : Fin (w.test e).mA) (j j' : Fin (w.test e).mB),
    2 < |bornCHSH (w.test e) i i' j j'| ∧
    ∃ (p : Fin (w.test e).mA) (q : Fin (w.test e).mB) (s : Set ℝ), MeasurableSet s ∧
      (|bornCHSH (w.test e) i i' j j'| - 2) / 6 ≤
        |condLam (w.test e) s p q - condLam (w.test e) s i j|
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English statement says what `Result` says: there is some test with |S_Q| > 2, a setting pair (p, q) and a measurable set s with |P(λ∈s|p,q) − P(λ∈s|i,j)| ≥ (|S_Q|−2)/6. The remark that s is "the set where the predetermined outcomes agree" describes how the proof finds s. `Result` only claims that some s exists, but that is commentary, not an extra claim. One small slip: the summary line says "S_Q" where it should say "|S_Q|".

- **From wild: no.** The proof uses only three parts of the hypothesis: `LocalDeterministic`, `QuantumStatistics` and the existence of a `BellViolation`. It never uses `FixedByInitialData` (the initial-data, "nature's conspiracy" part) or `¬SettingIndependent`. What remains is a plain theorem about probability: a deterministic local response model whose λ-law is allowed to depend on the settings must, if it reaches CHSH value S, have a total-variation shift of at least (S−2)/6 between setting pairs. This is Hall's relaxed Bell inequality S ≤ 2 + 3M, where M is the L1 distance between the conditional λ-distributions. Hall's M is twice the largest difference over sets, so the bound becomes (S−2)/6. That is known mathematics about measurement-dependent hidden-variable models, not a consequence of superdeterminism. The superdeterministic part of the hypothesis does no work. The `needs` model only shows that local determinism is needed, and that is a modelling assumption rather than the unusual claim.

- **Novelty: known.** The bound is the standard measurement-dependence relaxation of CHSH:
  - Hall (2010) built local deterministic models that need only part of measurement independence to be given up, and has the E = 2 + 3M relation: [arXiv:1007.5518](https://www.arxiv.org/abs/1007.5518), [v4](https://web3.arxiv.org/pdf/1007.5518).
  - Friedman, Guth, Hall, Kaiser and Gallicchio (2019) generalise it to a separate measurement dependence for each observer: [arXiv:1809.01307](https://arxiv.org/pdf/1809.01307), [Friedman et al. PDF](https://asfriedman.physics.ucsd.edu/Papers/Friedman+2019a.pdf), [MIT DSpace](https://dspace.mit.edu/entities/publication/39828a75-2705-4f73-8aa6-9ea95350342a).
  - A 2026 arXiv paper cites Hall's bound B = 2 + 3M and gives it as (S−2)/6 in set-difference units, the same constant as here: [arXiv:2608.18886](https://arxiv.org/pdf/2608.18886). I couldn't find the exact Hall equation it cites, but the 2 + 3M form agrees with Hall 2010, where M = 2/3 gives S = 4.

- **Verdict:** not worth keeping. The formalisation is correct, but it is a known relaxed-CHSH bound and doesn't depend on the superdeterministic hypothesis.
