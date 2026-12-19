# In a superdeterministic world, some Bell violation forces the settings to shift a hidden-variable event's probability by at least (S-2)/6

- Hypothesis: #2 Superdeterminism ([file](../../hypotheses/002-superdeterminism.md), [Lean](../../formal/H002.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [002-in-a-superdeterministic-world-some-bell-violation-forces-the-try2.lean](002-in-a-superdeterministic-world-some-bell-violation-forces-the-try2.lean)

## Result
Suppose `Hypothesis w` holds. Then some Bell test in `w`, with settings `i, i', j, j'`, has a CHSH value `S = E(i,j)+E(i,j')+E(i',j)-E(i',j')` with `|S| > 2`. For that test there is a measurable set `Λ` of hidden-variable values and a pair of settings `(k,l)` such that

  `|P(λ ∈ Λ | a=k, b=l) - P(λ ∈ Λ | a=i, b=j)| ≥ (|S| - 2)/6`.

The hypothesis only says the settings are "not independent" of λ. This result goes further and gives a lower bound on how far from independent they must be. The bound grows with the size of the violation. For a quantum-sized violation such as `S = 2√2`, changing the settings must change the probability of some hidden-variable event by about 0.138.

## How it follows from the hypothesis
1. From `Hypothesis`, take a test `e` with a Bell violation at `(i,i',j,j')`. Also take its local deterministic response functions `F(setting, λ)` and `G(setting, λ)`. The quantum-statistics and `¬SettingIndependent` conjuncts are not used.
2. (`lamMeas`, `lamMeas_real`, `lamMeas_univ`, `condLam_eq`) Fix a setting pair `(k,l)`. Then `S ↦ μ(λ ∈ S, a=k, b=l)` is a finite measure on ℝ with total mass `μ(a=k, b=l) > 0`. The conditional probability `condLam` is this measure divided by that mass.
3. (`corr_local`) By local determinism, the outcomes equal `F(k,λ)` and `G(l,λ)` almost everywhere. So each of the four outcome cells is an event about λ. Adding the cells gives `E(k,l) = 2 P(λ ∈ V_kl | k,l) - 1`, where `V_kl = {r | F(k,r) = G(l,r)}` is the set where the two outcomes agree.
4. (`common_bounds`, `bonf`) Take the conditional measure for `(i,j)` as the common measure. Checking all 16 Boolean cases gives `V_{i'j'} ⊆ V_ij ∪ V_ij' ∪ V_i'j` and the same inclusion for the complements. The union bound applied to each inclusion gives `0 ≤ d0+d1+d2-d3 ≤ 2`. This is the CHSH bound when every pair uses one common distribution of λ.
5. (`chsh_bound`) In the actual CHSH value, each pair is weighted by its own conditional measure. That differs from the common one by `D_p = condLam(V_p | p) - condLam(V_p | i,j)`. So `|S| ≤ 2 + 2(|D1|+|D2|+|D3|)`. If every shift were below `(|S|-2)/6`, this would give `|S| < |S|`, a contradiction. So one of the agree sets `V_p` is the required `Λ`.
6. (`main`) Apply step 5 to the violating test from step 1.

## Why the hypothesis is needed
`needs` uses the world `mkWorld (fun _ => 0)`. It has the same quantum statistics and the same CHSH violation, 2.8, but its hidden variable is constant. So `condLam` gives the same value for every setting pair and every event, and every shift is 0. Since `(|S|-2)/6 > 0`, Result fails. A Bell violation on its own forces nothing. The bound comes from the local deterministic dependence of the outcomes on λ, which ties the size of the violation to how strongly the settings depend on the hidden variable.

```lean
open MeasureTheory

section Sec
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Conditional probability `P(λ ∈ S | a = i, b = j)` of a hidden-variable event given the settings. -/
def condLam (T : BellTest Ω μ) (S : Set ℝ) (i : Fin T.mA) (j : Fin T.mB) : ℝ :=
  μ.real {ω | T.lam ω ∈ S ∧ T.a ω = i ∧ T.b ω = j} / μ.real {ω | T.a ω = i ∧ T.b ω = j}

/-- The CHSH combination of actual correlations. -/
def chsh (T : BellTest Ω μ) (i i' : Fin T.mA) (j j' : Fin T.mB) : ℝ :=
  corr T i j + corr T i j' + corr T i' j - corr T i' j'

end Sec

def Result (w : World) : Prop :=
  ∃ e : w.Exp, ∃ (i i' : Fin (w.test e).mA) (j j' : Fin (w.test e).mB),
    2 < |chsh (w.test e) i i' j j'| ∧
    ∃ S : Set ℝ, MeasurableSet S ∧ ∃ (k : Fin (w.test e).mA) (l : Fin (w.test e).mB),
      (|chsh (w.test e) i i' j j'| - 2) / 6 ≤
        |condLam (w.test e) S k l - condLam (w.test e) S i j|
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: Not worth keeping.

**1. Match.** The English matches Result. Result says: there is a test with |S| > 2, a measurable set Λ, and a setting pair (k,l) such that |P(Λ|k,l) − P(Λ|i,j)| ≥ (|S|−2)/6. The English says the same and claims nothing more. The worked figure (0.138 for S = 2√2) is just an example.

**2. From the wild part.** No. The English admits the proof never uses the quantum-statistics conjunct, the ¬SettingIndependent conjunct, or FixedByInitialData. It uses only two things: outcomes are local deterministic functions of the setting and λ, and some CHSH value goes above 2. That is Bell's theorem run in reverse with a number attached. Any local deterministic model that violates CHSH must have setting-dependent conditional distributions of λ, and the CHSH excess bounds how large that dependence is. This is standard mathematics about local hidden-variable models, true whether or not superdeterminism holds in nature. The "needs" counterexample does not change this. Remove local determinism and Result fails; that is just Bell's theorem again. It is not a consequence of superdeterminism as such. The parts that make the hypothesis wild play no role: initial data fixing the settings, and the cosmic-scale conspiracy. Either way, the answer is NO.

**3. Novelty.** This is a weaker form of Hall's 2010 measurement-dependence bounds.
- Hall defines M as the largest variational distance between λ-distributions under different setting pairs. He proves a tight bound for deterministic models: S ≤ 2 + 3M (this figure is from memory; the search confirmed only the "1/3 cost" result). That gives M ≥ (S−2)/3, and Hall's model reaches the maximum CHSH violation, 4, with M = 1/3.
- Result's bound (|S|−2)/6 is half of Hall's (|S|−2)/3, plausibly because it compares settings only against one reference pair (i,j). So the Lean result is a non-tight special case of a known theorem.
- Friedman, Guth, Hall, Kaiser and Gallicchio (2019) extend this to separate measurement-dependence levels for each observer, with tight relaxed CHSH bounds. Both papers are directly about superdeterminism and cosmic Bell tests.
- Barrett & Gisin (PRL 2011, cited from memory, not from this search) covers related ground.
- Search run: "Hall relaxing measurement independence CHSH bound measurement dependence local deterministic".

Sources:
- [Hall 2010, arXiv:1007.5518 ,  Local deterministic model of singlet state correlations based on relaxing measurement independence](https://arxiv.org/abs/1007.5518)
- [Friedman et al. 2019, arXiv:1809.01307 ,  Relaxed Bell inequalities with arbitrary measurement dependence for each observer](https://arxiv.org/pdf/1809.01307)
- [arXiv:2208.13634 ,  relaxed CHSH trade-offs between measurement dependence and hidden information](https://www.arxiv.org/pdf/2208.13634)
