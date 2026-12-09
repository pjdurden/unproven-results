# CHSH violation forces a minimum setting dependence of the hidden variable

- Hypothesis: #2 Superdeterminism ([file](../../hypotheses/002-superdeterminism.md), [Lean](../../formal/H002.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [002-chsh-violation-forces-a-minimum-setting-dependence-of-the-hi-try2.lean](002-chsh-violation-forces-a-minimum-setting-dependence-of-the-hi-try2.lean)

## Result
Take any world that satisfies the hypothesis, any Bell test in it, and any CHSH combination of settings (i, i', j, j'). Let S be the CHSH value of the actual statistics for that combination. Then there is a measurable set s of hidden-variable values whose probability, given one pair of settings, is larger than its probability given another pair by at least (|S| − 2)/6.

So the size of the observed violation alone sets a lower bound on how much the hidden-variable distribution must shift with the settings. At the quantum maximum S = 2√2, some event of the hidden variable must change probability by at least (2√2 − 2)/6 ≈ 0.138 between two setting pairs. In the frozen model, where S = 2.8, the shift must be at least 2/15.

## How it follows from the hypothesis
1. `agrEq`, `disEq`, `agrDisSum`, `corr_agree`: fix a setting pair (i, j). Let Agr be the probability that A = B together with settings (i, j), Dis the probability that A ≠ B together with (i, j), and M the probability of (i, j). Splitting into the four outcome cells gives corr(i,j) = (Agr − Dis)/M and Agr + Dis = M.
2. `agrAE`, `disAE`: local determinism gives A = F(a, λ) and B = G(b, λ) almost surely. So, given settings (i, j), the event "A = B" agrees almost surely with "λ ∈ Ag_ij = {r : F(i,r) = G(j,r)}". Likewise "A ≠ B" agrees with "λ ∈ D_ij = {r : F(i,r) ≠ G(j,r)}".
3. `corrAg`, `corrDis`: therefore corr(i,j) = 2 P_ij(Ag_ij) − 1 = 1 − 2 P_ij(D_ij). Here P_ij is the distribution of λ given settings (i, j).
4. `boolDis`, `boolAg`: for each value of λ, D_{i'j'} ⊆ D_ij ∪ D_ij' ∪ D_i'j and Ag_{i'j'} ⊆ Ag_ij ∪ Ag_ij' ∪ Ag_i'j. This is the deterministic core of CHSH.
5. `real3`, `subadd3`: apply subadditivity under the single distribution P_{i'j'}.
6. `gap`: if S ≥ 0, then S − 2 = 2(P_{i'j'}(D_{i'j'}) − P_ij(D_ij) − P_ij'(D_ij') − P_i'j(D_i'j)). By step 5 this is at most twice the sum of three gaps of the form P_{i'j'}(X) − P_kl(X), so one gap is at least (S − 2)/6. If S ≤ 0, the same argument with the Ag sets gives the bound (−S − 2)/6.
7. `main`: apply `gap` to every test, using the local determinism that the hypothesis supplies.

## Why the hypothesis is needed
`needs` uses the frozen model `mkWorld (fun _ => 0)`. It has the same settings, outcomes and quantum statistics as the satisfying model, so its CHSH value at (0,1,0,1) is still 2.8 (`chsh0`). But its hidden variable is the constant 0. For every set s, the conditional probability is then the same number for every setting pair (`condP0`), so every gap is 0, which is below (2.8 − 2)/6.

So a Bell violation with quantum statistics does not by itself force the bound. The bound comes from the hypothesis that local deterministic hidden variables produce the outcomes. Under that hypothesis, a violation can only come from the hidden variable's distribution depending on the settings, and it must depend on them by at least the stated amount.

```lean
open MeasureTheory

/-- Probability that the hidden variable lies in `s`, given the settings `(i, j)`. -/
def condP {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (T : BellTest Ω μ) (s : Set ℝ)
    (i : Fin T.mA) (j : Fin T.mB) : ℝ :=
  μ.real {ω | T.lam ω ∈ s ∧ T.a ω = i ∧ T.b ω = j} / μ.real {ω | T.a ω = i ∧ T.b ω = j}

/-- The CHSH combination of the actual correlations. -/
def chsh {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (T : BellTest Ω μ)
    (i i' : Fin T.mA) (j j' : Fin T.mB) : ℝ :=
  corr T i j + corr T i j' + corr T i' j - corr T i' j'

/-- In every Bell test and for every CHSH combination with value `S`, some event of the
hidden variable changes its conditional probability between two setting pairs by at least
`(|S| - 2) / 6`. -/
def Result (w : World) : Prop :=
  ∀ e : w.Exp, ∀ (i i' : Fin (w.test e).mA) (j j' : Fin (w.test e).mB),
    ∃ s : Set ℝ, MeasurableSet s ∧
      ∃ (k k' : Fin (w.test e).mA) (l l' : Fin (w.test e).mB),
        (|chsh (w.test e) i i' j j'| - 2) / 6 ≤
          condP (w.test e) s k l - condP (w.test e) s k' l'
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English statement says the same thing as `Result`. For every test in the world and every CHSH quadruple, there is a measurable set s and two setting pairs where P(λ∈s | k,l) − P(λ∈s | k′,l′) ≥ (|S|−2)/6. When |S| ≤ 2 the bound holds trivially (take k=k′, l=l′), and the English doesn't claim otherwise. The worked figures are correct: (2√2−2)/6 ≈ 0.138, and 0.8/6 = 2/15.
- **Does it rest on the wild part? No.** The proof uses only `LocalDeterministic`, meaning A = F(a,λ) and B = G(b,λ). That is the ordinary Bell modelling assumption, not the superdeterministic part. It never uses `¬SettingIndependent`, `FixedByInitialData` (initial data, the cosmic-Bell story) or `QuantumStatistics`. What it proves is the contrapositive of the deterministic CHSH bound with a number attached: for any local deterministic model, |S| − 2 ≤ 6·max over pairs of the shift in P(λ∈X). Steps 4–6 are the textbook CHSH set-inclusion argument plus subadditivity, so the result is known mathematics given a standard modelling assumption. The `needs` example doesn't change this. The frozen world fails `Hypothesis` because a constant λ contradicts `¬SettingIndependent`, but the point it actually makes is that local determinism together with a violation forces setting dependence. That is the definition of measurement dependence in this literature, not a consequence of superdeterminism. The hypothesis also already says "¬SettingIndependent"; `Result` only measures how large that dependence must be, and that measurement is the known part.
- **Novelty: known.** This is a relaxed Bell–CHSH inequality with measurement dependence, the line of work started by M. J. W. Hall (PRL 105, 250404 (2010); PRA 84, 022102 (2011)). There a distance M between the hidden-variable distributions under different settings bounds the CHSH value. A total-variation shift of at least (S−2)/6 is the same as an L1 distance of at least (S−2)/3, i.e. S ≤ 2 + 3M. That is the Hall-type relaxed CHSH bound for deterministic models, and the constant here is no stronger than the tight bounds in the literature. Friedman, Guth, Hall, Kaiser and Gallicchio (PRA 99, 012121 (2019)) give tight per-observer versions, saturated by locally causal models. The 2019 paper also argues that relaxing measurement independence doesn't require superdeterminism, which further weakens the link to the "wild" hypothesis. Search: "Hall relaxed Bell inequality measurement dependence CHSH bound local deterministic".
- **Verdict:** don't keep it. It's a correct but weaker restatement of a known 2010–2019 result, and it depends only on the non-wild local-determinism part of the hypothesis.

Sources:
- [Friedman et al. 2019, Relaxed Bell inequalities with arbitrary measurement dependence for each observer (arXiv 1809.01307)](https://arxiv.org/pdf/1809.01307)
- [MIT DSpace record](https://dspace.mit.edu/handle/1721.1/120708)
- [Friedman et al. PDF (UCSD)](https://asfriedman.physics.ucsd.edu/Papers/Friedman+2019a.pdf)
- [Kimura et al., relaxed CHSH with hiddenness (arXiv 2208.13634)](https://www.arxiv.org/pdf/2208.13634)
