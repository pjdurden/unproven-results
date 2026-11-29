# Local hidden variables tie the CHSH excess to how strongly the hidden variable depends on the settings

- Hypothesis: #2 Superdeterminism ([file](../../hypotheses/002-superdeterminism.md), [Lean](../../formal/H002.lean))
- Date: 2026-11-29
- Status: REJECTED
- Lean: [002-local-hidden-variables-tie-the-chsh-excess-to-how-strongly-t-try2.lean](002-local-hidden-variables-tie-the-chsh-excess-to-how-strongly-t-try2.lean)

## Result

Take any Bell test in a superdeterministic world and any two settings on each side, i, i′ for Alice and j, j′ for Bob. Write CHSH = E(i,j) + E(i,j′) + E(i′,j) − E(i′,j′) for the actual correlations. Then some measurable set S of hidden-variable values and two setting pairs p, q satisfy

  |CHSH| − 2 ≤ 6 · |P(λ ∈ S | p) − P(λ ∈ S | q)|.

Every unit of CHSH violation therefore has a cost. The hidden variable's distribution must change between setting pairs by at least one sixth of the excess, and this gap shows up on one concrete event. For example, a violation of 14/5 forces a conditional-probability gap of at least 2/15.

## How it follows from the hypothesis

1. **Outcomes as sets of hidden-variable values.** The hypothesis says each test is local and deterministic: A = F(a, λ) and B = G(b, λ) almost surely. So the event {A = x, B = y, a = k, b = l} is almost surely the event {λ ∈ E_{kl}^{xy}, a = k, b = l}, where E_{kl}^{xy} = {r : F(k,r) = x, G(l,r) = y}. This is `obs_eq_pn`.
2. **Correlations as single probabilities.** Additivity of the measure (`pn_add`, `pn_univ`) gives E(k,l) = 2·P(λ ∈ S⁺_{kl} | k,l) − 1, where S⁺_{kl} = {r : F(k,r) = G(l,r)}. This is `corr_formula`.
3. **Parity bounds under one fixed distribution.** For every r, the four products F(·,r)G(·,r) multiply to +1. So an odd number of the sets S⁺ (or of their complements) cannot be missing at r. This gives the inclusions S⁺_{i′j′} ⊆ S⁺_{ij} ∪ S⁺_{ij′} ∪ S⁺_{i′j}, and the same for the complements. Subadditivity turns them into two inequalities (`pn_sub3`, `pn_compl`). Under the single distribution P(· | i,j), with d_p = P(λ ∈ S⁺_p | i,j), they give 0 ≤ d₁ + d₂ + d₃ − d₄ ≤ 2.
4. **Comparing distributions.** The real CHSH is 2(c₁ + c₂ + c₃ − c₄) − 2, where c_p = P(λ ∈ S⁺_p | p) and c₁ = d₁. Combined with step 3, |CHSH| − 2 ≤ 2(|c₂ − d₂| + |c₃ − d₃| + |c₄ − d₄|). This is `chshFinish`.
5. **Pick the largest gap.** Suppose every set and every two pairs gave a gap below (|CHSH| − 2)/6. Then the three gaps in step 4 would add up to less than (|CHSH| − 2)/2, a contradiction. So one of S⁺_{ij′}, S⁺_{i′j}, S⁺_{i′j′} works, compared between its own setting pair and (i,j) (`mdBound`, `main`).

## Why the hypothesis is needed

The proof uses the hypothesis's main physical claim: outcomes are local deterministic functions of the setting and the hidden variable. Without it the Result fails, even with exact quantum statistics and a real Bell violation.

The world `mkWorld (fun _ => 0)` has the same singlet-type state, observables, settings and outcomes as the model in the problem statement, but its hidden variable is constant. There CHSH = 3/5 + 3/5 + 4/5 + 4/5 = 14/5. Every conditional probability P(λ ∈ S | p) equals P(0 ∈ S), so every gap is 0, and the Result would need 4/5 ≤ 0. The Hypothesis fails in that world because the hidden variable is trivially independent of the settings.

So the bound is a property of superdeterministic hidden-variable models. In such a model the observed CHSH excess sets a lower limit on how strongly the hidden variable depends on the settings.

```lean
open MeasureTheory

/-- Probability that the hidden variable lies in `S`, given the setting pair `(i, j)`. -/
def condLam {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (T : BellTest Ω μ) (S : Set ℝ)
    (i : Fin T.mA) (j : Fin T.mB) : ℝ :=
  μ.real {ω | T.lam ω ∈ S ∧ T.a ω = i ∧ T.b ω = j} / μ.real {ω | T.a ω = i ∧ T.b ω = j}

/-- The CHSH combination of the actual correlations. -/
def chsh {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (T : BellTest Ω μ)
    (i i' : Fin T.mA) (j j' : Fin T.mB) : ℝ :=
  corr T i j + corr T i j' + corr T i' j - corr T i' j'

/-- In every Bell test, any CHSH excess over 2 is at most six times the change, between two
setting pairs, of the conditional probability of some hidden-variable event. -/
def Result (w : World) : Prop :=
  ∀ (e : w.Exp) (i i' : Fin (w.test e).mA) (j j' : Fin (w.test e).mB),
    ∃ S : Set ℝ, MeasurableSet S ∧ ∃ (k k' : Fin (w.test e).mA) (l l' : Fin (w.test e).mB),
      |chsh (w.test e) i i' j j'| - 2 ≤
        6 * |condLam (w.test e) S k l - condLam (w.test e) S k' l'|
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**1. Match.** The "Result" paragraph says what the Lean `Result` says. For every test and every i, i′, j, j′, there is a measurable S and two setting pairs (k,l), (k′,l′) with |CHSH| − 2 ≤ 6·|P(λ∈S|k,l) − P(λ∈S|k′,l′)|. The example also checks out: an excess of 4/5 forces a gap of at least 2/15. So the statement itself matches.

The framing around it is misleading in two ways:
- It calls local determinism "the hypothesis's main physical claim." The new part of superdeterminism is that the settings depend on the hidden variable. Local determinism is the ordinary Bell modelling assumption.
- It says the counterexample `mkWorld (fun _ => 0)` fails the Hypothesis "because the hidden variable is trivially independent of the settings." That world also fails `LocalDeterministic`: the outcomes vary while λ is constant, so they can't be functions of (setting, λ). That failure is the real reason the Result breaks there. The text hides this and makes it look as if the bound depends on setting dependence.

A small error too: ψ = |00⟩ + |11⟩ is the Φ⁺ Bell state, not the "singlet-type" state.

**2. The result doesn't come from the wild part.** The proof (steps 1–5) uses only `LocalDeterministic`, plus measurability and `settings_pos`. It never uses the parts that make the hypothesis wild:
- `¬SettingIndependent` (the superdeterministic correlation)
- `FixedByInitialData`
- `QuantumStatistics`
- the existence of a Bell violation

So the Result holds for every local deterministic hidden-variable model, whether or not the settings depend on λ. If you assume independence, every gap is zero and you get back the ordinary CHSH bound |CHSH| ≤ 2. This is a quantitative version of Bell's theorem for models that relax measurement independence. It is standard mathematics, and superdeterminism only supplies the context.

**3. Novelty: already known.** This is Hall's relaxed CHSH inequality, |CHSH| ≤ 2 + 3M. Hall defines M as the largest variational (L1) distance, ∫|ρ(λ|p) − ρ(λ|q)| dλ, between the hidden-variable distributions under two setting pairs. That distance equals 2·sup_S |P(S|p) − P(S|q)|. So 3M = 6·(largest gap), which is exactly the Lean statement and its constant 6.
- The original is Hall, PRL 105, 250404 (2010), arXiv:1007.5518. It also shows the bound is tight: maximal violation at M = 2/3, "1/3 of free will."
- Friedman, Guth, Hall, Kaiser and Gallicchio, PRA 99, 012121 (2019) generalize it. This is the same group as the cosmic Bell test cited in the hypothesis.
- Step 4 of the proof, summing three conditional-distribution gaps against a fixed reference distribution, is essentially Hall's argument.

Searched: "Hall measurement dependence relaxed Bell inequality CHSH ≤ 2 + 3M local deterministic".

**Verdict: don't keep it.** It's a correct Lean formalization of a 2010 result. The hypothesis is used only through the standard local-determinism assumption, and the text misdescribes why the hypothesis is needed.

Sources:
- [Hall 2010, arXiv:1007.5518](https://arxiv.org/pdf/1007.5518)
- [arXiv abs 1007.5518](https://www.arxiv.org/abs/1007.5518)
- [Friedman et al. 2019, relaxed Bell inequalities (UCSD PDF)](https://asfriedman.physics.ucsd.edu/Papers/Friedman+2019a.pdf)
- [MIT DSpace record, Friedman et al.](https://dspace.mit.edu/entities/publication/39828a75-2705-4f73-8aa6-9ea95350342a)
- [Hall, arXiv:2208.13634](https://www.arxiv.org/pdf/2208.13634)
- [arXiv:2608.18886 (states the 2+3M convention)](https://arxiv.org/pdf/2608.18886)
