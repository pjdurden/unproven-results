# Superdeterministic Bell violation requires measurement dependence of at least (S − 2)/8

- Hypothesis: #2 Superdeterminism ([file](../../hypotheses/002-superdeterminism.md), [Lean](../../formal/H002.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [002-superdeterministic-bell-violation-requires-measurement-depen-try3.lean](002-superdeterministic-bell-violation-requires-measurement-depen-try3.lean)

## Result

Take any Bell test in a superdeterministic world and any setting indices i, i′ for Alice and j, j′ for Bob. Let S = E(i,j) + E(i,j′) + E(i′,j) − E(i′,j′) be the CHSH value of the actual correlations. Then there is a measurable set s of hidden-variable values and a setting pair (k,l) such that

|P(λ∈s, a=k, b=l) − P(λ∈s)·P(a=k, b=l)| ≥ ((S − 2)/8) · P(a=k, b=l).

Divide both sides by P(a=k, b=l). The bound then says that learning the settings (k,l) moves the probability of the event λ∈s by at least (S − 2)/8. The settings must be correlated with the hidden variable, and the needed correlation grows linearly with the size of the violation. At the quantum maximum S = 2√2, the shift is at least (√2 − 1)/4 ≈ 0.10.

## How it follows from the hypothesis

1. (`corr_mul`) Split each setting pair's ensemble into histories where the outcomes agree and histories where they disagree, then split each part by outcome values. This gives E(k,l)·P(k,l) = P(k,l) − 2·P(A≠B, a=k, b=l).
2. (`transfer`) The hypothesis makes each test local deterministic: almost surely A = F(a,λ) and B = G(b,λ). So the event {A≠B, a=k, b=l} equals {λ ∈ D_kl, a=k, b=l} almost everywhere, where D_kl = {r : F(k,r) ≠ G(l,r)}. Each D_kl is measurable (`dset_meas`).
3. (`pair_eq`) Write the probability from step 2 as dev(D_kl,k,l) + P(λ∈D_kl)·P(k,l). Here dev is the deviation from setting independence. This gives E(k,l)·P = P − 2·dev − 2·ρ_kl·P, where ρ_kl = P(λ∈D_kl).
4. (`bell_incl`, `bell3`) Checking every Boolean case shows D_{i′j′} ⊆ D_{i′j} ∪ D_{ij} ∪ D_{ij′}. Subadditivity of the unconditional law of λ then gives ρ_{i′j′} ≤ ρ_{i′j} + ρ_{ij} + ρ_{ij′}. This is the Bell argument, applied only to the unconditional distribution of λ.
5. (`bnd`, `quant_bound`) Suppose every |dev| were below K·P, with K = (S−2)/8. Step 3 then puts each E(k,l) within 2K of 1 − 2ρ_kl. Adding the four bounds and using step 4 gives S < 2 + 8K = S, a contradiction.
6. (`main`) The hypothesis makes every test local deterministic, so the bound holds in every test of the world.

## Why the hypothesis is needed

The world `mkWorld (fun _ => 0)` has the same quantum statistics, with CHSH value 2.8 at indices (0,1,0,1). Its hidden variable is constant, so every deviation from independence is 0 (`const_indep`), and its outcomes are not functions of the local setting and λ. The required lower bound (0.8/8)·(1/4) is positive, so the Result fails there (`needs`). The bound comes from the local deterministic hidden variables of the hypothesis. It has content exactly when the CHSH value exceeds 2, and the hypothesis guarantees that such a test exists.

```lean
open MeasureTheory

/-- The CHSH combination `E(i,j) + E(i,j') + E(i',j) - E(i',j')` of the actual correlations. -/
def chsh {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (T : BellTest Ω μ)
    (i i' : Fin T.mA) (j j' : Fin T.mB) : ℝ :=
  corr T i j + corr T i j' + corr T i' j - corr T i' j'

/-- Deviation from statistical independence of the event `λ ∈ s` and the settings `(k, l)`. -/
def dev {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (T : BellTest Ω μ) (s : Set ℝ)
    (k : Fin T.mA) (l : Fin T.mB) : ℝ :=
  μ.real {ω | T.lam ω ∈ s ∧ T.a ω = k ∧ T.b ω = l} -
    μ.real {ω | T.lam ω ∈ s} * μ.real {ω | T.a ω = k ∧ T.b ω = l}

/-- In every Bell test and for every choice of CHSH indices, some event about the hidden
variable has its probability shifted by at least `(S - 2)/8` by learning the settings. -/
def Result (w : World) : Prop :=
  ∀ e : w.Exp, ∀ (i i' : Fin (w.test e).mA) (j j' : Fin (w.test e).mB),
    ∃ s : Set ℝ, MeasurableSet s ∧ ∃ (k : Fin (w.test e).mA) (l : Fin (w.test e).mB),
      (chsh (w.test e) i i' j j' - 2) / 8 *
          w.μ.real {ω | (w.test e).a ω = k ∧ (w.test e).b ω = l} ≤
        |dev (w.test e) s k l|
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**1. Match.** The English statement matches `Result`. It gives the right inequality, `(S−2)/8 · P(a=k,b=l) ≤ |P(λ∈s,a=k,b=l) − P(λ∈s)P(a=k,b=l)|`. It is quantified over every test and every choice of indices, with some measurable `s` and some setting pair `(k,l)`. The conditional-probability reading is correct: dividing by `P(k,l)` gives `|P(λ∈s | k,l) − P(λ∈s)|`. The value at the quantum maximum, (√2−1)/4 ≈ 0.104, is also correct. Two small points should be stated. First, when S ≤ 2 the bound says nothing, and the English does say so. Second, the opening phrase "in a superdeterministic world" suggests the bound depends on superdeterminism. It doesn't, as point 2 explains.

**2. From the wild part: NO.** The proof outline uses only `LocalDeterministic` from the Hypothesis. That is the ordinary local-hidden-variable assumption of Bell's 1964 setup, not the wild claim. The outline never uses `FixedByInitialData`, `QuantumStatistics` or `¬SettingIndependent`. The wild part of superdeterminism is that the settings are correlated with λ. In this proof that correlation is the conclusion, not an input. So the theorem says that a local deterministic model with CHSH S > 2 must violate measurement independence by at least (S−2)/8. That is the contrapositive of Bell/CHSH with a quantitative slack term. It is known mathematics and holds for any local deterministic model, superdeterministic or not.

The counterexample `mkWorld (fun _ => 0)` doesn't change this. It drops local determinism, which is the standard assumption, not the speculative one. The Hypothesis also asserts `¬SettingIndependent` outright, so the only new content is a numerical bound. It is also a weak bound. It measures the deviation event by event, and the tight relaxed CHSH inequalities in the literature use better-chosen measures (variational distance, mutual information).

**3. Novelty: KNOWN.** Quantitative bounds on how much measurement dependence is needed to violate CHSH are an established literature:
- Hall, "Local deterministic model of singlet state correlations based on relaxing measurement independence," PRL 105, 250404 (2010), and "Relaxed Bell inequalities and Kochen-Specker theorems," PRA 84, 022102 (2011). These bound CHSH in terms of a measurement-dependence measure M for deterministic models. I'm citing these from memory; the search didn't open them.
- Barrett & Gisin, "How much measurement independence is needed to demonstrate nonlocality?" PRL 106, 100406 (2011). Also cited from memory: my search only showed the paper being listed by others, not its result.
- Friedman, Guth, Hall, Kaiser & Gallicchio, "Relaxed Bell inequalities with arbitrary measurement dependence for each observer," PRA 99, 012121 (2019). The search confirmed that it gives tight relaxed CHSH bounds that generalize Hall and Banik et al., and that ~1/15 bit of mutual information is enough to reproduce a CHSH violation. https://arxiv.org/abs/1809.01307 ; https://ar5iv.labs.arxiv.org/html/1809.01307 ; https://dspace.mit.edu/handle/1721.1/120708

The (S−2)/8 form with an event-wise deviation may not appear in exactly this form, but it is a looser special case of these results.

**Verdict:** not worth keeping. It's a correct formalization of a known, weaker version of relaxed-measurement-independence Bell bounds. It doesn't depend on the speculative content of superdeterminism.

Sources:
- [Friedman et al. 2019, arXiv:1809.01307](https://arxiv.org/pdf/1809.01307)
- [ar5iv version](https://ar5iv.labs.arxiv.org/html/1809.01307)
- [MIT DSpace record](https://dspace.mit.edu/handle/1721.1/120708)
