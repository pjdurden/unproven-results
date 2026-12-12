# A Bell violation from superdeterminism forces a quantified setting dependence of the hidden variable

- Hypothesis: #2 Superdeterminism ([file](../../hypotheses/002-superdeterminism.md), [Lean](../../formal/H002.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [002-a-bell-violation-from-superdeterminism-forces-a-quantified-s-try2.lean](002-a-bell-violation-from-superdeterminism-forces-a-quantified-s-try2.lean)

## Result

Take a world satisfying the hypothesis. It contains a Bell test with settings `i, i'` for Alice and `j, j'` for Bob whose CHSH value `S` has `|S| > 2`. For that test there are three measurable sets `s₁, s₂, s₃` of hidden-variable values such that

`|S| ≤ 2 + 2·(Δ₁ + Δ₂ + Δ₃)`,

where `Δ₁ = |P(λ ∈ s₁ | i, j) − P(λ ∈ s₁ | i', j')|`, `Δ₂ = |P(λ ∈ s₂ | i, j') − P(λ ∈ s₂ | i', j')|` and `Δ₃ = |P(λ ∈ s₃ | i', j) − P(λ ∈ s₃ | i', j')|`.

So moving the settings from `(i', j')` to one of the other three pairs changes the probability of some hidden-variable event by at least `(|S| − 2)/6`. At the Tsirelson value `2√2` that minimum change is about `0.138`. The sets are specific ones. `s₁` is the set of `λ` where Alice's response to `i` equals Bob's response to `j`, and `s₂, s₃` are built the same way from their setting pairs.

## How it follows from the hypothesis

1. The hypothesis gives a test whose CHSH value exceeds 2. It also gives local deterministic response functions `F(i, λ)` and `G(j, λ)` that hold almost surely.
2. **`obs_K`.** Because the response functions hold almost surely, each observed frequency `P(x, y | i, j)` equals the measure of `{F(i, λ) = x, G(j, λ) = y, a = i, b = j}` divided by `P(a = i, b = j)`.
3. **`corr_formula`.** Splitting into the cases where the outcomes agree and where they differ (`unionEq`, `unionNe`, `Jsplit`) gives `E(i, j) = 2·P(λ ∈ s_ij | i, j) − 1`, where `s_ij = {λ : F(i, λ) = G(j, λ)}`.
4. **`incl_pos`, `incl_neg`.** Checking all 16 Boolean cases shows `s_{i'j'} ⊆ s_ij ∪ s_ij' ∪ s_i'j`. The same inclusion holds for the complements.
5. **`condLam_le3`, `condLam_compl`.** Under the one conditional law at `(i', j')`, these inclusions give `0 ≤ q(s₁) + q(s₂) + q(s₃) − q(s₄) ≤ 2`.
6. **`core`.** Write each correlation as `2(q + d) − 1`, where `d` is the shift away from the `(i', j')` law. The CHSH value then lies between `−2 − 2Σ|d|` and `2 + 2Σ|d|`.
7. **`main`.** Step 6 together with the violation `|S| > 2` from the hypothesis gives the result.

## Why the hypothesis is needed

Take the frozen model with a constant hidden variable, `mkWorld (fun _ => 0)`. Its quantum statistics are the same, and its CHSH value is still above 2. But there every conditional probability `P(λ ∈ s | i, j)` equals `P(0 ∈ s)` for all settings, so every shift is 0. The Result would then require `2 < |S| ≤ 2`, which is impossible (`needs`). The bound only appears when the outcomes come from local deterministic hidden variables and those variables still produce a Bell violation, which is exactly the superdeterministic claim. The Result turns the plain "not independent" into a definite minimum size for the dependence.

```lean
open MeasureTheory

section StmtDefs
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Conditional probability that the hidden variable lies in `s`, given settings `(i, j)`. -/
def condLam (T : BellTest Ω μ) (i : Fin T.mA) (j : Fin T.mB) (s : Set ℝ) : ℝ :=
  μ.real {ω | T.lam ω ∈ s ∧ T.a ω = i ∧ T.b ω = j} / μ.real {ω | T.a ω = i ∧ T.b ω = j}

/-- The CHSH combination of the actual correlations. -/
def chsh (T : BellTest Ω μ) (i i' : Fin T.mA) (j j' : Fin T.mB) : ℝ :=
  corr T i j + corr T i j' + corr T i' j - corr T i' j'

end StmtDefs

def Result (w : World) : Prop :=
  ∃ (e : w.Exp) (i i' : Fin (w.test e).mA) (j j' : Fin (w.test e).mB) (s₁ s₂ s₃ : Set ℝ),
    MeasurableSet s₁ ∧ MeasurableSet s₂ ∧ MeasurableSet s₃ ∧
    2 < |chsh (w.test e) i i' j j'| ∧
    |chsh (w.test e) i i' j j'| ≤ 2 + 2 *
      (|condLam (w.test e) i j s₁ - condLam (w.test e) i' j' s₁| +
       |condLam (w.test e) i j' s₂ - condLam (w.test e) i' j' s₂| +
       |condLam (w.test e) i' j s₃ - condLam (w.test e) i' j' s₃|)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
**Match.** The core inequality in the English (|S| ≤ 2 + 2(Δ₁+Δ₂+Δ₃), with the sets measurable and the shifts measured against the (i′,j′) conditional law) matches `Result`. The corollary "some Δ ≥ (|S|−2)/6, about 0.138 at Tsirelson" follows from it correctly. But the English claims more than the Lean says. It says "The sets are specific ones": s₁ = {λ : F(i,λ) = G(j,λ)} and so on. `Result` only says some measurable s₁, s₂, s₃ exist. Which sets they are comes from the proof, not the statement. The "why the hypothesis is needed" section is also commentary, not part of `Result`. It is accurate, though: the frozen model fails `LocalDeterministic`, not just `¬SettingIndependent`. Since the English overstates the statement, MATCH is NO.

**From wild.** `Result` is the standard relaxed-CHSH, or measurement-dependence, inequality. It holds for any local deterministic hidden-variable model, and is applied here to a test that also shows |S| > 2. The proof outline uses only `LocalDeterministic` and `BellViolation`. `QuantumStatistics`, `FixedByInitialData` and `¬SettingIndependent` do no work: the last one follows from the result rather than feeding it. So the statement is known mathematics (Bell/CHSH with measurement independence dropped, plus a triangle inequality on conditional laws) applied to premises the hypothesis supplies. The superdeterministic content (initial data fixing settings, cosmic conspiracy, the quasar-test constraints) plays no part. Concluding "local determinism + Bell violation ⇒ setting dependence of size at least (|S|−2)/c" is exactly why measurement dependence was introduced as a loophole. It is a restatement, not a consequence of the wild claim.

**Novelty.** Quantitative trade-offs between a CHSH violation and the distance between the conditional hidden-variable distributions p(λ|a,b) are established literature:
- Hall, PRL 105, 250404 (2010), and PRA 84, 022102 (2011), "Relaxed Bell inequalities and Kochen-Specker theorems".
- Barrett & Gisin, PRL 106, 100406 (2011).
- Banik et al. (2012).
- Friedman, Guth, Hall, Kaiser & Gallicchio, PRA 99, 012121 (2019), arXiv:1809.01307. This gives tight relaxed CHSH bounds, measurement-dependent for each observer, and contains Hall's earlier bounds as special cases.

The bound here, with three fixed events and the (i′,j′) law as reference, is a weaker, event-wise version of the usual total-variation bounds (|S| ≤ 2 + c·M). The specific constant and form may not appear verbatim, but it adds nothing conceptually new.

**Verdict:** not worth keeping. The search snippets did not show the exact "2 + distance" formula, so the link to Hall's specific bounds rests on what I know of those papers, not on text I read.

Searches: "relaxed Bell inequality measurement dependence CHSH bound 2 + distance conditional distributions hidden variable Hall".

Sources:
- [Friedman et al. 2019, arXiv:1809.01307](https://arxiv.org/pdf/1809.01307)
- [Friedman et al. PDF (UCSD)](https://asfriedman.physics.ucsd.edu/Papers/Friedman+2019a.pdf)
- [MIT DSpace record](https://dspace.mit.edu/handle/1721.1/120708)
- [HMC publication page](https://www.hmc.edu/physics/?p=6451)
- [Kimura et al., arXiv:2206.06196](https://arxiv.org/pdf/2206.06196v2)
- [arXiv:2208.13634](https://www.arxiv.org/pdf/2208.13634)
