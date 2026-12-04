# A Bell violation forces a minimum shift in the hidden-variable distribution across setting choices

- Hypothesis: #2 Superdeterminism ([file](../../hypotheses/002-superdeterminism.md), [Lean](../../formal/H002.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [002-a-bell-violation-forces-a-minimum-shift-in-the-hidden-variab-try2.lean](002-a-bell-violation-forces-a-minimum-shift-in-the-hidden-variab-try2.lean)

## Result

Let S be the measured CHSH value. In a world that satisfies the hypothesis, some Bell test with settings i, i', j, j' has |S| > 2. In that test there is a measurable event s about the hidden variable λ and a setting pair (k, l) such that

  |P(λ ∈ s | a=k, b=l) − P(λ ∈ s | a=i', b=j')| ≥ (|S| − 2)/6.

So the distribution of the hidden variable has to change with the setting choice. The size of the change is at least proportional to how far the data exceed the Bell bound. The hypothesis only says that some dependence exists. This result gives a lower bound on how large it is, set by the observed statistics.

## How it follows from the hypothesis

1. `main`: the hypothesis supplies a test e and settings i, i', j, j' with |S| > 2. It also gives local determinism for that test: A = F(a, λ) and B = G(b, λ) almost surely, with F and G measurable.
2. `corr_lhv`: for each setting pair, E(i,j) = 2·P(λ ∈ s_ij | i,j) − 1, where s_ij = {r : F(i,r) = G(j,r)}. Three facts give this:
   - The four outcome cells add up to the setting cell (`mR_total`).
   - The two agreeing cells together make up the event {A = B} (`mR_agree`).
   - By local determinism, that event equals {λ ∈ s_ij} almost everywhere.
3. `mR_bell` and `bell_ref`: take a single distribution, λ given the reference pair (i', j'). Let R_k be the probabilities of the four agreement sets under it. Then R4 ≤ R1 + R2 + R3 and R1 + R2 + R3 ≤ 2 + R4.
   - These follow from two pointwise facts about ±1 values: s4 ⊆ s1 ∪ s2 ∪ s3, and s1 ∩ s2 ∩ s3 ⊆ s4.
   - Inclusion-exclusion turns these facts into the two bounds.
   - Dividing by the positive setting probability gives the conditional form (`ineq_div`).
   - This is the CHSH inequality for one common distribution.
4. `pick3`: let P_k be the probability of s_k under its own pair's conditional distribution, and let D_k = P_k − R_k be its shift from the reference. Then S = 2(R1+R2+R3−R4) − 2 + 2(D1+D2+D3). With step 3 this gives |S| ≤ 2 + 2(|D1|+|D2|+|D3|), so the largest |D_k| is at least (|S|−2)/6.
5. `lhv_shift`: the largest shift belongs to an agreement set s_k. That set is measurable (`measSet_eq`, `meas_comp`), and its setting pair is (i,j), (i,j') or (i',j).

## Why the hypothesis is needed

`needs` uses the frozen world `mkWorld (fun _ => 0)`. It has the same quantum statistics and the same CHSH violation, 2.2. Its hidden variable is constant, though, so every conditional distribution of λ is the same and every shift is 0. The bound would then require |S| ≤ 2, which is false. So the bound comes from local determinism together with the Bell violation. Quantum statistics alone, or a violation alone, do not give it.

```lean
open MeasureTheory

/-- Conditional probability that the hidden variable lies in `s`, given the setting pair. -/
def condP {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (T : BellTest Ω μ)
    (i : Fin T.mA) (j : Fin T.mB) (s : Set ℝ) : ℝ :=
  μ.real {ω | T.lam ω ∈ s ∧ T.a ω = i ∧ T.b ω = j} / μ.real {ω | T.a ω = i ∧ T.b ω = j}

/-- The CHSH combination of the actual correlations. -/
def chsh {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (T : BellTest Ω μ)
    (i i' : Fin T.mA) (j j' : Fin T.mB) : ℝ :=
  corr T i j + corr T i j' + corr T i' j - corr T i' j'

/-- Some Bell test exceeds the CHSH bound, and some hidden-variable event changes its
conditional probability between two setting choices by at least a sixth of the excess. -/
def Result (w : World) : Prop :=
  ∃ e : w.Exp, ∃ (i i' : Fin (w.test e).mA) (j j' : Fin (w.test e).mB),
    2 < |chsh (w.test e) i i' j j'| ∧
    ∃ s : Set ℝ, MeasurableSet s ∧ ∃ (k : Fin (w.test e).mA) (l : Fin (w.test e).mB),
      |chsh (w.test e) i i' j j'| - 2 ≤
        6 * |condP (w.test e) k l s - condP (w.test e) i' j' s|
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English claim says what `Result` says. Some test has |S| > 2, and some measurable λ-event s and setting pair (k,l) satisfy |P(s|k,l) − P(s|i',j')| ≥ (|S|−2)/6. The writeup also says (k,l) is one of (i,j), (i,j') or (i',j). That restriction appears only in the explanation of the proof, not in the claimed Result, so it is not an overclaim. One thing makes the statement look stronger than it is: the result is an existential over all measurable s. It is really a lower bound on the total-variation distance between the conditional distributions of λ for two setting pairs, which is the standard way to measure setting dependence.
- **FROM_WILD.** The result uses only two pieces of the hypothesis: `LocalDeterministic` and `BellViolation`. It never uses `¬SettingIndependent`, `FixedByInitialData` (the "initial data fix the settings" part, which is the actual superdeterminism), or `QuantumStatistics`. What remains is the contrapositive of the CHSH theorem with numbers attached: if a local deterministic model has CHSH value |S|, its λ-distribution must shift by at least about (|S|−2)/c between setting pairs. That is known mathematics, Hall's relaxed Bell inequality, applied to one case. The constant here is a loose 6, where the known bounds are tight. The `needs` counterexample only shows that a model with no setting dependence cannot violate CHSH, which is Bell's theorem. It does not show that the superdeterministic content does any work. So the hypothesis is used as a standard Bell-theorem premise, not as anything new.
- **NOVELTY.** This is the known "relaxed Bell inequality / measurement-dependence" bound:
  - M.J.W. Hall, PRL 105, 250404 (2010) and PRA 84, 022102 (2011). Hall bounds CHSH by a measurement-dependence measure M, which is a total-variation distance between hidden-variable distributions conditioned on different setting pairs.
  - Barrett & Gisin, PRL 106, 100406 (2011), "How much measurement independence is needed to demonstrate nonlocality?"
  - Friedman, Guth, Hall, Kaiser & Gallicchio, PRA 99, 012121 (2019). They give tight per-observer versions, written in the cosmic-Bell-test setting that the hypothesis itself cites.
  - I did not open the papers' full texts. The exact tight constant should be checked there, but the problem is already settled and the result here is weaker than the published bounds.
- **Verdict:** a weaker restatement of a known relaxed-CHSH bound that rests on non-wild premises. Not worth keeping.

Sources:
- [Hall, Relaxed Bell inequalities and Kochen-Specker theorems (arXiv:1102.4467)](https://arxiv.org/pdf/1102.4467)
- [Friedman et al., Relaxed Bell inequalities with arbitrary measurement dependence for each observer (arXiv:1809.01307)](https://arxiv.org/pdf/1809.01307)
- [MIT DSpace copy of Friedman et al.](https://dspace.mit.edu/entities/publication/39828a75-2705-4f73-8aa6-9ea95350342a)
- [Friedman et al. PDF (UCSD)](https://asfriedman.physics.ucsd.edu/Papers/Friedman+2019a.pdf)
- [A unifying framework for relaxations of the causal assumptions in Bell's theorem (arXiv:1411.4648)](https://arxiv.org/pdf/1411.4648)
- [Kimura, Susuki, Morisue (arXiv:2206.06196)](https://arxiv.org/pdf/2206.06196v2)
- [arXiv:2208.13634](https://www.arxiv.org/pdf/2208.13634)
