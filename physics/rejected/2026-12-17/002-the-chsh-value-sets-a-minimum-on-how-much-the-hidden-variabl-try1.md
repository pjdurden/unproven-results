# The CHSH value sets a minimum on how much the hidden variable must depend on the settings

- Hypothesis: #2 Superdeterminism ([file](../../hypotheses/002-superdeterminism.md), [Lean](../../formal/H002.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [002-the-chsh-value-sets-a-minimum-on-how-much-the-hidden-variabl-try1.lean](002-the-chsh-value-sets-a-minimum-on-how-much-the-hidden-variabl-try1.lean)

## Result
Assume the hypothesis holds. Take any Bell test, any settings i, i' for A and j, j' for B, and let S = E(i,j) + E(i,j') + E(i',j) - E(i',j') be the observed CHSH value. Then there is a measurable event s about the hidden variable whose probability changes by at least (|S| - 2)/6 between two setting pairs:

|P(λ ∈ s | k, l) - P(λ ∈ s | k', l')| ≥ (|S| - 2)/6.

So the size of a Bell violation sets a lower bound on the conspiracy between the settings and the hidden variable. In the frozen model `test1` the CHSH value is 2.8, so some event about λ must shift by at least 0.133 when the settings change. At the quantum maximum 2√2 the shift must be at least about 0.138. The bound says something only when |S| > 2.

## How it follows from the hypothesis
1. `Ev`, `ev_pos`, `condLam_eq`, `obs_eq'`: for each setting pair (k,l), restrict μ to the event {a = k, b = l}. This event has positive measure (`settings_pos`), so every conditional probability is a ratio of the restricted measure.
2. `corr_formula`: local determinism gives A = F(a, λ) and B = G(b, λ) almost surely. On {a = k, b = l}, the event {A = B} is therefore almost surely equal to λ⁻¹ C_kl, where C_kl = {r : F(k,r) = G(l,r)}. Splitting the four outcome cells (`alg`) gives E(k,l) = 2 P(λ ∈ C_kl | k,l) - 1.
3. `bool4`, `chsh_sets`, `ratio_bounds`: for ±1 values, F(i') = G(j') forces at least one of F(i) = G(j), F(i) = G(j'), F(i') = G(j). The same holds with every equality negated. So for any one distribution of λ, the combination of the four C-probabilities lies in [0, 2]. This is the CHSH bound under a single fixed distribution of λ, here the one for the pair (i,j).
4. `key`: for each of the other three pairs p, write P(λ ∈ C_p | p) = P(λ ∈ C_p | i,j) + d_p. Steps 2 and 3 then give |S| - 2 ≤ 2(|d_ij'| + |d_i'j| + |d_i'j'|). So at least one shift is at least (|S| - 2)/6, and the event that carries it, C_p, is measurable.
5. `main`: apply `key` to every test, using the local deterministic part of the hypothesis.

## Why the hypothesis is needed
`needs` uses the world `mkWorld (fun _ => 0)`. It has the same quantum statistics as the model, with CHSH value 2.8 (`chsh0`), but its hidden variable is constant. So P(λ ∈ s | k,l) does not depend on the settings (`condLam0`), and every shift is 0. The Result would require a shift of at least 0.8/6, so it fails in this world. A Bell violation by itself does not give the Result. The hypothesis's local deterministic hidden variables are what force the shift.

```lean
open MeasureTheory

/-- Conditional probability that the hidden variable lies in `s`, given settings `(i, j)`. -/
def condLam {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (T : BellTest Ω μ) (s : Set ℝ)
    (i : Fin T.mA) (j : Fin T.mB) : ℝ :=
  μ.real {ω | T.lam ω ∈ s ∧ T.a ω = i ∧ T.b ω = j} / μ.real {ω | T.a ω = i ∧ T.b ω = j}

/-- The CHSH combination of actual correlations. -/
def chsh {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (T : BellTest Ω μ)
    (i i' : Fin T.mA) (j j' : Fin T.mB) : ℝ :=
  corr T i j + corr T i j' + corr T i' j - corr T i' j'

/-- In every Bell test, the observed CHSH value forces some hidden-variable event to shift its
probability by at least `(|S| - 2)/6` between two setting choices. -/
def Result (w : World) : Prop :=
  ∀ e : w.Exp, ∀ (i i' : Fin (w.test e).mA) (j j' : Fin (w.test e).mB),
    ∃ s : Set ℝ, MeasurableSet s ∧ ∃ (k k' : Fin (w.test e).mA) (l l' : Fin (w.test e).mB),
      (|chsh (w.test e) i i' j j'| - 2) / 6 ≤
        |condLam (w.test e) s k l - condLam (w.test e) s k' l'|
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English claim matches `Result`. Both say: for every test and every choice of i, i', j, j', there is a measurable event s and two setting pairs where P(λ∈s | k,l) and P(λ∈s | k',l') differ by at least (|S|−2)/6. The examples are right. In the frozen model E(0,0)=E(0,1)=0.6, E(1,0)=0.8 and E(1,1)=−0.8, so S=2.8 and the bound is 0.8/6≈0.133. At the quantum maximum, (2√2−2)/6≈0.138. When |S|≤2 the statement holds trivially (take k=k', l=l'), and the English says so.
- **From the wild part: no.** The proof uses only `LocalDeterministic` (outcomes are functions of the local setting and λ), together with `settings_pos` from the modelling assumptions. It never uses the superdeterministic content: `FixedByInitialData`, `¬SettingIndependent`, or the cosmic initial-data story. It does not use `QuantumStatistics` either. What remains is the CHSH argument for local deterministic models with the conditional distribution of λ allowed to vary, which is ordinary mathematics. The "needs" counterexample does not change this. It only shows that a constant λ, which is not local-deterministic for these outcomes, fails the Result. That is Bell's theorem, not evidence that the result depends on superdeterminism.
- **Novelty: known.** This is the measurement-dependence relaxation of CHSH due to M. J. W. Hall (PRL 105, 250404 (2010); PRA 84, 022102 (2011)). Hall's measure M is the largest L1 distance between ρ(λ|x,y) and ρ(λ|x',y'). His bound for deterministic models is |S| ≤ 2+3M, if I recall the constant correctly; the search below did not confirm the exact form. The largest shift in the probability of any event is the total-variation distance, which equals M/2. So |S| ≤ 2+3M is the same statement as "some event shifts by at least (|S|−2)/6", which is the claimed Result. Friedman, Guth, Hall, Kaiser and Gallicchio (PRA 99, 012121, 2019) extend these bounds and make them tight, and treat Hall's earlier bounds and those of Banik et al. as special cases. So the Lean result restates a known theorem. Its bound may also be weaker than the tight ones in that paper.
- **Searches:** one standard search, "Hall relaxed Bell inequalities measurement dependence CHSH bound variational distance". The citations and the exact constant in |S| ≤ 2+3M come from my memory of Hall's papers; the search results did not show them. Sources: https://arxiv.org/pdf/1809.01307 ; https://dspace.mit.edu/handle/1721.1/120708 ; https://arxiv.org/pdf/2206.06196v2 ; https://arxiv.org/pdf/2208.13634v1
- **Verdict:** not worth keeping. It is a known corollary of Bell/CHSH (Hall 2010/2011), and the superdeterministic part of the hypothesis is decoration.
