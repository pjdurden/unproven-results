# In a superdeterministic Bell violation, the hidden variable's distribution must shift between setting choices by at least half the excess over 2

- Hypothesis: #2 Superdeterminism ([file](../../hypotheses/002-superdeterminism.md), [Lean](../../formal/H002.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [002-in-a-superdeterministic-bell-violation-the-hidden-variable-s-try2.lean](002-in-a-superdeterministic-bell-violation-the-hidden-variable-s-try2.lean)

## Result
Under the hypothesis, some Bell test in the world has a CHSH value c with |c| > 2. In that test there are measurable hidden-variable events S₁, S₂, S₃ such that, taking the setting pair (i, j) as reference,

(|c| − 2)/2 ≤ |P(λ∈S₁ | i,j′) − P(λ∈S₁ | i,j)| + |P(λ∈S₂ | i′,j) − P(λ∈S₂ | i,j)| + |P(λ∈S₃ | i′,j′) − P(λ∈S₃ | i,j)|.

So the setting dependence is quantitative, with the violation as a lower bound: the conditional law of λ moves, in total variation, by at least (|c| − 2)/6 for some change of settings. At the Tsirelson value 2√2 the three shifts add up to at least √2 − 1 ≈ 0.41, so one of them is at least about 0.138.

## How it follows from the hypothesis
1. From `Hypothesis`, pick a test with `BellViolation` at settings (i, i′, j, j′). That test is `LocalDeterministic`, so there are measurable F and G with A = F(a, λ) and B = G(b, λ) almost surely.
2. For each setting pair (k, l), set E_kl = {r | F(k, r) = G(l, r)}. This set is measurable because it is the preimage of the diagonal of Bool × Bool (`measE`).
3. Correlation formula (`corrForm`): corr(k, l) = 2·P(λ ∈ E_kl | k, l) − 1. The four outcome events partition the event "settings = (k, l)" (`unionM` and disjoint unions). The two agreement events have the same measure as {λ ∈ E_kl, settings = (k, l)}, because A and B agree almost surely with F and G (`measure_congr`).
4. Pointwise Boolean facts: E_ij ∩ E_ij′ ∩ E_i′j ⊆ E_i′j′ (`boolB`) and E_i′j′ ⊆ E_ij ∪ E_ij′ ∪ E_i′j (`boolA`).
5. Under the single reference law ν = P(· | i, j), two applications of the inclusion-exclusion bound ν(X) + ν(Y) ≤ 1 + ν(X∩Y) (`twoLe`), plus monotonicity and subadditivity, give 0 ≤ ν(E_ij) + ν(E_ij′) + ν(E_i′j) − ν(E_i′j′) ≤ 2.
6. Write c = 2·(that ν-sum) + 2·(d₁ + d₂ − d₃) − 2, where each d is the difference between a pair's own conditional law and ν on its own E set. Then |c| ≤ 2 + 2(|d₁| + |d₂| + |d₃|), with S₁ = E_ij′, S₂ = E_i′j, S₃ = E_i′j′.

## Why the hypothesis is needed
The counter-model `needs` is the world from `notAlways`. It has exact quantum statistics, the same CHSH violation, and settings fixed by initial data, but the hidden variable is constant. Every conditional law P(λ ∈ S | k, l) is then equal to P(0 ∈ S), so the right-hand side is 0 while the left-hand side is positive. Result fails there because the outcomes are not local deterministic functions of λ. The bound comes from local determinism together with an actual Bell violation, which is the content of the superdeterministic hypothesis. Quantum statistics and settings fixed by initial data do not give it on their own.

```lean
open MeasureTheory

/-- Probability of a hidden-variable event given a pair of settings. -/
def condP {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (T : BellTest Ω μ) (S : Set ℝ)
    (i : Fin T.mA) (j : Fin T.mB) : ℝ :=
  μ.real {ω | T.lam ω ∈ S ∧ T.a ω = i ∧ T.b ω = j} / μ.real {ω | T.a ω = i ∧ T.b ω = j}

/-- The CHSH combination of the actual correlations. -/
def chsh {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (T : BellTest Ω μ)
    (i i' : Fin T.mA) (j j' : Fin T.mB) : ℝ :=
  corr T i j + corr T i j' + corr T i' j - corr T i' j'

/-- Some test violates CHSH, and the conditional law of the hidden variable shifts between
setting pairs, in total, by at least half the excess of the violation over 2. -/
def Result (w : World) : Prop :=
  ∃ e : w.Exp, ∃ (i i' : Fin (w.test e).mA) (j j' : Fin (w.test e).mB),
    2 < |chsh (w.test e) i i' j j'| ∧
    ∃ S1 S2 S3 : Set ℝ, MeasurableSet S1 ∧ MeasurableSet S2 ∧ MeasurableSet S3 ∧
      (|chsh (w.test e) i i' j j'| - 2) / 2 ≤
        |condP (w.test e) S1 i j' - condP (w.test e) S1 i j| +
        |condP (w.test e) S2 i' j - condP (w.test e) S2 i j| +
        |condP (w.test e) S3 i' j' - condP (w.test e) S3 i j|
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English title and the main inequality say what `Result` says. The extra claims also follow: each |ΔcondP(S)| is at most the total-variation distance, so some setting change moves λ's law by at least (|c|−2)/6. At 2√2 the bound gives √2−1 ≈ 0.414, and ≈ 0.138 per shift. The "why the hypothesis is needed" paragraph about `notAlways` is commentary, not part of the claim. It is correct: there λ is constant, but the outcomes depend on the full history `decR r`, so `LocalDeterministic` fails.
- **From the wild part: no.** The proof uses only two parts of the hypothesis: `LocalDeterministic` (A = F(a,λ), B = G(b,λ)) and `BellViolation`. It never uses the wild parts: `FixedByInitialData`, `QuantumStatistics`, or `¬SettingIndependent`. What remains is a standard fact about any deterministic local model: a CHSH value above 2 forces the conditional law of λ to depend on the settings, with the excess as a lower bound. That is plain math about measurement dependence, not a consequence of superdeterminism specifically. In fact it reproves part of the hypothesis (`¬SettingIndependent`) in quantitative form. The "initial data fix everything" part, which is what makes superdeterminism wild, plays no role.
- **Novelty: known.** This is the "relaxed Bell inequality" result. M.J.W. Hall bounds CHSH for deterministic local models in terms of a measurement-dependence measure M, the maximum variational distance between ρ(λ|x,y) and ρ(λ|x′,y′) (PRL 105, 250404 (2010); PRA 84, 022102 (2011)). Barrett and Gisin (PRL 106, 100406 (2011)) do the same. Friedman, Guth, Hall, Kaiser and Gallicchio (PRA 99, 012121 (2019)) give tight per-observer versions. This one splits the bound into three pairwise shifts against a reference pair and has its own constant. That is a minor variant: Hall's bound is tight, so this one is at best equal to it or weaker. I did not check whether the 1/2 factor matches Hall's constant exactly.
- **Verdict:** Not worth keeping as a new result. It is a correctly formalised special case of known relaxed-Bell bounds, and it doesn't use what makes the hypothesis wild.

Sources:
- [Hall, Local deterministic model of singlet state correlations based on relaxing measurement independence (arXiv:1007.5518)](https://arxiv.org/pdf/1007.5518)
- [Friedman et al., Relaxed Bell inequalities with arbitrary measurement dependence for each observer (arXiv:1809.01307)](https://arxiv.org/pdf/1809.01307)
- [MIT DSpace record of the same paper](https://dspace.mit.edu/handle/1721.1/120708)
- [Kimura et al., measurement dependence vs hiddenness trade-off (arXiv:2206.06196)](https://arxiv.org/pdf/2206.06196v2)
- [Relaxed CHSH via hidden information (arXiv:2208.13634)](https://www.arxiv.org/pdf/2208.13634)
