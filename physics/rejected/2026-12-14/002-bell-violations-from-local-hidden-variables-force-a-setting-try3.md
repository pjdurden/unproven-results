# Bell violations from local hidden variables force a setting dependence of at least (|S| − 2)/8

- Hypothesis: #2 Superdeterminism ([file](../../hypotheses/002-superdeterminism.md), [Lean](../../formal/H002.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [002-bell-violations-from-local-hidden-variables-force-a-setting-try3.lean](002-bell-violations-from-local-hidden-variables-force-a-setting-try3.lean)

## Result

Take any world satisfying the hypothesis. Then:

1. Some Bell test reaches a CHSH value |S| > 2.
2. A quantitative bound holds in every Bell test of that world. Pick any configuration of settings i, i' (one side) and j, j' (other side), and let S = E(i,j) + E(i,j') + E(i',j) − E(i',j') be its CHSH value. Then for one of the four setting pairs (k,l) there is a measurable event s for the hidden variable with

   |P(λ ∈ s | a = k, b = l) − P(λ ∈ s)| ≥ (|S| − 2)/8.

So the settings must be correlated with the hidden variable, and the correlation must be at least proportional to how far the test exceeds 2. In the violating test, learning the settings changes the probability of some event about λ by at least (|S| − 2)/8, which is strictly positive. For example, a test reaching S = 2√2 needs a shift of at least (√2 − 1)/4, about 0.10.

The hypothesis only says that setting independence fails. It does not say how large the failure is. The bound above gives a size, and it holds in every test of the world, not only the violating one.

## How it follows from the hypothesis

1. **Outcomes from λ (`corr_formula`).** By local determinism, almost surely A = F(a, λ) and B = G(b, λ). Split the event {a = i, b = j} into "outcomes agree" and "outcomes disagree". Then split each part by the value of A (`mr_split`, `s1` to `s3`, `c1` to `c4`). This gives E(i,j) = 2·P(A = B | i,j) − 1. On {a = i, b = j}, the outcomes agree exactly when λ lies in s_ij = {r : F(i,r) = G(j,r)}, up to a null set (`mr_ae`). So E(i,j) = 2·P(λ ∈ s_ij | i,j) − 1.
2. **Splitting off the shift (`hd`).** Write P(λ ∈ s_ij | i,j) = P(λ ∈ s_ij) + d_ij, where d_ij is `condShift`. Then E(i,j) = 2(q_ij + d_ij) − 1, with q_ij = P(λ ∈ s_ij).
3. **Classical CHSH for the unconditioned λ (`q_bounds`).** Pointwise Boolean facts (`bool_lo`, `bool_hi`), union bounds and complements give 0 ≤ q_ij + q_ij' + q_i'j − q_i'j' ≤ 2.
4. **Combining (`dep_bound`).** Steps 2 and 3 give |S| − 2 ≤ 2(|d_ij| + |d_ij'| + |d_i'j| + |d_i'j'|). If every shift had 8|d| < |S| − 2, the right-hand side would be too small, which is a contradiction. So at least one shift reaches (|S| − 2)/8.
5. **Putting it together (`main`).** Local determinism holds in every test, so part 2 holds in every test. The Bell violation in the hypothesis gives part 1.

## Why the hypothesis is needed

The counterexample (`needs`) is the quantum model with a constant hidden variable. It has the same quantum statistics and a CHSH value of 2.8. Because λ is constant, every conditional shift is exactly 0, so the bound fails. In that model the outcomes are not local functions of the settings and λ. The bound comes from combining local hidden variables with Bell violations, which is the central claim of superdeterminism.

```lean
open MeasureTheory

/-- CHSH combination of the actual correlations. -/
def chsh {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (T : BellTest Ω μ)
    (i i' : Fin T.mA) (j j' : Fin T.mB) : ℝ :=
  corr T i j + corr T i j' + corr T i' j - corr T i' j'

/-- `P(λ ∈ s | a = i, b = j) - P(λ ∈ s)`: how much learning the settings shifts the
probability of the hidden-variable event `s`. -/
def condShift {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (T : BellTest Ω μ)
    (i : Fin T.mA) (j : Fin T.mB) (s : Set ℝ) : ℝ :=
  μ.real {ω | T.lam ω ∈ s ∧ T.a ω = i ∧ T.b ω = j} / μ.real {ω | T.a ω = i ∧ T.b ω = j} -
    μ.real {ω | T.lam ω ∈ s}

/-- In every CHSH configuration, some setting pair shifts some hidden-variable event by at
least `(|S| - 2)/8`. -/
def DependenceBound {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (T : BellTest Ω μ) : Prop :=
  ∀ (i i' : Fin T.mA) (j j' : Fin T.mB),
    (∃ s, MeasurableSet s ∧ |chsh T i i' j j'| - 2 ≤ 8 * |condShift T i j s|) ∨
    (∃ s, MeasurableSet s ∧ |chsh T i i' j j'| - 2 ≤ 8 * |condShift T i j' s|) ∨
    (∃ s, MeasurableSet s ∧ |chsh T i i' j j'| - 2 ≤ 8 * |condShift T i' j s|) ∨
    (∃ s, MeasurableSet s ∧ |chsh T i i' j j'| - 2 ≤ 8 * |condShift T i' j' s|)

def Result (w : World) : Prop :=
  (∃ (e : w.Exp) (i i' : Fin (w.test e).mA) (j j' : Fin (w.test e).mB),
    2 < |chsh (w.test e) i i' j j'|) ∧ ∀ e : w.Exp, DependenceBound (w.test e)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English says what `Result` says: some test has |S| > 2, and in every test, for each CHSH configuration, one of the four setting pairs (k,l) has a measurable λ-event s with |P(λ∈s | k,l) − P(λ∈s)| ≥ (|S|−2)/8. It doesn't overclaim. The line "strictly positive in the violating test" follows directly from the two parts. One cosmetic point: the title says the violations come "from local hidden variables", but `Result` itself contains no locality assumption. That is fine as a description of the hypothesis.
- **Does it rest on the wild part? No.** The `DependenceBound` part uses only `LocalDeterministic`: A = F(a,λ), B = G(b,λ) almost surely. That is the standard Bell modelling assumption, not the superdeterministic part. The proof sketch shows this. It is the textbook CHSH bound on the λ-marginal (0 ≤ q_ij + q_ij' + q_i'j − q_i'j' ≤ 2) plus the triangle inequality, which gives |S| − 2 ≤ 2Σ|d_kl|. That is the quantitative contrapositive of Bell's theorem, valid for any local deterministic model. These parts of the hypothesis are never used:
  - `¬SettingIndependent`
  - `FixedByInitialData`
  - `QuantumStatistics`
  - the initial data / cosmic past

  Part 1 (some test has |S| > 2) just restates the `BellViolation` conjunct. The "why the hypothesis is needed" counterexample only shows that local determinism is needed, which is Bell's theorem again. So the result is known mathematics applied to the modelling assumptions, with the wild part along for decoration.
- **Novelty: known.** Relaxed Bell–CHSH inequalities that bound how much measurement dependence (correlation between λ and the settings) a local deterministic model needs to reach a given CHSH value are well established:
  - Hall's 2010 PRL builds a local deterministic model that reaches the maximal CHSH violation (2√2) by giving up 1/3 of measurement independence.
  - Hall 2011 and Banik et al. give relaxed CHSH bounds of the form |S| ≤ 4 − 2(1−M) style.
  - Friedman, Guth, Hall, Kaiser and Gallicchio (PRA 99, 012121, 2019) give tight relaxed CHSH bounds for arbitrary measurement dependence on each side, and say the earlier bounds are special cases.

  The constant 1/8 and the "best of four setting pairs, single event s" form are a weaker, non-tight variant of these. I did not check whether this exact constant appears in print, but the result is not new in substance.
- **Searches.** One query: "Hall relaxed Bell inequality measurement dependence CHSH bound local deterministic". I only read abstracts and excerpts of the papers below.
  - Hall 2010: https://arxiv.org/abs/1007.5518
  - Friedman et al. 2019: https://asfriedman.physics.ucsd.edu/Papers/Friedman+2019a.pdf and https://arxiv.org/pdf/1809.01307
  - MIT DSpace record of the same paper: https://dspace.mit.edu/entities/publication/39828a75-2705-4f73-8aa6-9ea95350342a
  - Related: https://arxiv.org/pdf/1304.7409
- **Verdict:** not worth keeping. It is a weak restatement of a known relaxed-CHSH bound, and it doesn't depend on superdeterminism.
