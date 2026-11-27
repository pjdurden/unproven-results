# In a superdeterministic world, every Bell test with uncertain outcomes contains a class of initial data in which the statistics depend on the distant setting

- Hypothesis: #2 Superdeterminism ([file](../../hypotheses/002-superdeterminism.md), [Lean](../../formal/H002.lean))
- Date: 2026-11-25
- Status: REJECTED
- Lean: [002-in-a-superdeterministic-world-every-bell-test-with-uncertain-try2.lean](002-in-a-superdeterministic-world-every-bell-test-with-uncertain-try2.lean)

## Result

Take any Bell test of the world in which quantum mechanics makes every single outcome uncertain: each result of each local setting has positive Born probability. The state may be entangled or a product state, and no Bell inequality needs to be violated. Then:

* In the full ensemble, each side's outcome frequencies do not depend on the distant setting.
* There is a class `S` of values of the hidden variable for which this fails. It is also, up to probability zero, a class of initial data of the universe. Among the histories with `lam` in `S`, two distant settings both occur with positive probability, with the local setting held fixed, and the local outcome has different frequencies for the two.

The class is defined without reference to settings or outcomes. Quantum no-signalling therefore holds only after averaging over initial data. "Signalling" here means dependence of conditional frequencies on the distant setting. It is not a claim that anyone can control the settings or the class.

## How it follows from the hypothesis

1. `proj_add`, `born_right`, `born_left`: the two spectral projections add to 1, so the Born marginals do not see the distant setting. With quantum statistics (`margA`, `margB`), this gives no signalling on average.
2. `freqA_num`, `freqB_num`: by local determinism, the event `A = x` in a setting cell coincides almost surely with the event that the hidden variable lies in `X = {l : F(i,l) = x}`.
3. `posA`, `posB`: positive Born marginals give `X` and its complement positive weight in each cell.
4. `core`: suppose no class signals. Apply this to the class `(S ∩ X) ∪ Xᶜ`, the class `X ∪ (S ∩ Xᶜ)`, and the whole line. Each gives a cross-multiplication identity between two cells with different distant settings. Together they force the hidden variable to have the same distribution in both cells. So silence of one binary outcome in all classes fixes the whole distribution.
5. `sideA` covers Bob's setting and `sideB` covers Alice's. `indep` joins any two cells through a third, sums over cells, and obtains full statistical independence of the hidden variable and the settings.
6. This contradicts the superdeterministic clause, which is assumed for every test, so some class signals. The initial data fix the hidden variable, so the class is an initial-data class (`main`).

## Why the hypothesis is needed

The clause that settings are never independent of the hidden variable is used at step 6. It cannot be replaced by Bell's theorem, because the result covers tests that violate no inequality. `silent_of_indep` proves that a local deterministic test with independent settings has no signalling class at all. `needs` gives a world with uncertain outcomes whose hidden variable is constant, hence independent of the settings, and there the Result fails.

```lean
open MeasureTheory

section ResultDefs
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Probability that the hidden variable lies in `S` and the settings are `(i, j)`. -/
def cell (T : BellTest Ω μ) (S : Set ℝ) (i : Fin T.mA) (j : Fin T.mB) : ℝ :=
  μ.real {ω | T.lam ω ∈ S ∧ T.a ω = i ∧ T.b ω = j}

/-- Frequency of `A = x` at settings `(i, j)`, among histories with hidden variable in `S`. -/
def freqA (T : BellTest Ω μ) (S : Set ℝ) (i : Fin T.mA) (j : Fin T.mB) (x : Bool) : ℝ :=
  μ.real {ω | T.A ω = x ∧ T.lam ω ∈ S ∧ T.a ω = i ∧ T.b ω = j} / cell T S i j

/-- Frequency of `B = y` at settings `(i, j)`, among histories with hidden variable in `S`. -/
def freqB (T : BellTest Ω μ) (S : Set ℝ) (i : Fin T.mA) (j : Fin T.mB) (y : Bool) : ℝ :=
  μ.real {ω | T.B ω = y ∧ T.lam ω ∈ S ∧ T.a ω = i ∧ T.b ω = j} / cell T S i j

/-- Every single outcome has positive Born probability. -/
def Uncertain (T : BellTest Ω μ) : Prop :=
  (∀ i x, 0 < born T.ψ (proj (T.OA i) x) 1) ∧ (∀ j y, 0 < born T.ψ 1 (proj (T.OB j) y))

/-- In the full ensemble, local frequencies do not depend on the distant setting. -/
def NoSignalOnAverage (T : BellTest Ω μ) : Prop :=
  (∀ i j j' x, ∑ y : Bool, obs T i j x y = ∑ y : Bool, obs T i j' x y) ∧
  (∀ i i' j y, ∑ x : Bool, obs T i j x y = ∑ x : Bool, obs T i' j x y)

/-- Among histories with hidden variable in `S`, the frequency of some local outcome differs
between two distant settings that both occur there. -/
def SignalsIn (T : BellTest Ω μ) (S : Set ℝ) : Prop :=
  (∃ i j j', cell T S i j ≠ 0 ∧ cell T S i j' ≠ 0 ∧
    freqA T S i j true ≠ freqA T S i j' true) ∨
  (∃ i i' j, cell T S i j ≠ 0 ∧ cell T S i' j ≠ 0 ∧
    freqB T S i j true ≠ freqB T S i' j true)

end ResultDefs

/-- Every Bell test with uncertain outcomes is free of signalling on average, but signals
within some class of hidden variables, which is a class of initial data. -/
def Result (w : World) : Prop :=
  ∀ e : w.Exp, Uncertain (w.test e) →
    NoSignalOnAverage (w.test e) ∧
    ∃ S V : Set ℝ, MeasurableSet S ∧ MeasurableSet V ∧
      (∀ᵐ ω ∂w.μ, ((w.test e).lam ω ∈ S ↔ w.init ω ∈ V)) ∧
      SignalsIn (w.test e) S
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN

NOTES:

**MATCH**
- The headline, the no-signalling bullet and the basic form of the class bullet do agree with `Result`.
- "The class is defined without reference to settings or outcomes" is not in `Result`, and nothing proves it. `Result` only asserts that some measurable S ⊆ ℝ exists.
 - The author's own step 4 builds the candidate classes as (S∩X) ∪ Xᶜ and X ∪ (S∩Xᶜ), with X = {l : F(i,l) = x}. X is defined by an outcome at a particular setting.
 - Nothing stops `lam` from encoding the settings, since `lam`, a and b are all functions of `init`. In such worlds, classes of `lam` can be classes of settings.
 - At most, S is a set of `lam` values that is uniform across cells. The English says more than that.
- "Quantum no-signalling therefore holds only after averaging over initial data" is looser than the theorem, which gives at least one signalling class per uncertain test. Since `init` need not determine outcomes beyond `lam` and the settings, and V is arbitrary, the "initial-data" wording carries little content.

**FROM_WILD**
- The clause `¬ SettingIndependent` is used, and the `needs` countermodel shows it cannot be dropped. The problem is that the conclusion is that same clause in other words.
 - Given local determinism and uncertain outcomes, the argument (step 4–5) plus the author's `silent_of_indep` gives: some class signals ⇔ `lam` is not independent of the settings. This is an equivalence, so the signalling half of `Result` restates the assumed clause.
 - By determinism, "frequency of A = true in S at (i,j)" equals P(lam ∈ S∩X | i,j) / P(lam ∈ S | i,j). It depends on j only through P(lam | i,j). So the conclusion says that setting-dependence of the law of `lam` appears in a ratio of that law.
- The bridge is elementary measure theory. If two probability laws have equal ratios P(S∩X)/P(S) for every S, and X and Xᶜ both have positive weight, the laws are equal. S may be any set, so it can be picked to expose the difference.
- The other parts are standard or immediate:
 - No signalling on average is the usual Born-marginal identity. It uses only `QuantumStatistics`.
 - The initial-data class is V = h⁻¹(S), immediate from `lam = h(init)`.
 - The Bell-violation clause is not used.
 - The universal quantifier over tests is only instantiated test by test. Even for product states, dependence is assumed for every test, not derived.

**NOVELTY**
- I judge the physics known. I did not find this exact "some class S signals" lemma stated and proved in this form, for arbitrary uncertain tests including product states. The search was limited (two web searches and the pages below), and I read ar5iv versions through a summarizer, not the full PDFs.
- Closest prior work: I. Sen and A. Valentini, "Superdeterministic hidden-variables models I: non-equilibrium and signalling" (Proc. R. Soc. A, 2020).
 - Marginal independence holds at equilibrium and generally fails for nonequilibrium distributions.
 - The condition is equal measure of S_{A+} under ρ(λ|M_A,M_B) and ρ(λ|M_A,M_B′).
 - The mechanism is the setting-dependent distribution itself, with no transition sets.
 - The violation is a statistical correlation with the distant setting, not an actual signal. The claim carries the same disclaimer.
 - Conditioning on `lam` ∈ S is a special choice of nonequilibrium distribution: ρ(λ|i,j) restricted to S and renormalized. The proposed result is therefore an existence version of their point.
- Antecedent: Valentini, "Signal-Locality in Hidden-Variables Theories". Deterministic hidden-variables theories hide signalling only in equilibrium.

Searches:
- "superdeterministic hidden-variables models nonequilibrium and signalling Sen Valentini marginal-independence depends on distant setting"
- "violation of measurement independence local deterministic hidden variables conditional on hidden variable subset signalling equivalent statistical independence theorem superdeterminism no-signalling fine-tuning"

Sources:
- [Sen & Valentini I, arXiv:2003.11989](https://arxiv.org/abs/2003.11989)
- [Sen & Valentini I, ar5iv text](https://ar5iv.labs.arxiv.org/html/2003.11989)
- [Sen & Valentini I, Proc. R. Soc. A](https://royalsocietypublishing.org/doi/10.1098/rspa.2020.0212)
- [Valentini, Signal-Locality, quant-ph/0106098](https://ar5iv.labs.arxiv.org/html/quant-ph/0106098)

Search hits, not opened:
- [Paper II of the series, arXiv:2003.12195](https://arxiv.org/abs/2003.12195v2)
- [Invariant-set theory analysis, arXiv:2107.04761](https://arxiv.org/html/2107.04761)
