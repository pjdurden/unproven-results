# In some Bell test, the results assigned to unperformed measurements must miss the Born correlation, by at least an amount set by the CHSH excess

- Hypothesis: #2 Superdeterminism ([file](../../hypotheses/002-superdeterminism.md), [Lean](../../formal/H002.lean))
- Date: 2026-11-25
- Status: REJECTED
- Lean: [002-in-some-bell-test-the-results-assigned-to-unperformed-measur-try1.lean](002-in-some-bell-test-the-results-assigned-to-unperformed-measur-try1.lean)

## Result
Some Bell test in the world has the following properties.

1. Its outcomes admit a local account: `A = F(a, lam)` and `B = G(b, lam)` almost surely. Such an account also assigns definite results to the measurements that were not made.
2. Four of its settings have Born-rule CHSH value `S` with `|S| > 2`.
3. For **every** local account `(F, G)` of the actual outcomes:
   - Among histories where a pair `(k, l)` was measured, the assigned results have exactly the Born correlation. This holds for every pair.
   - For at least one of the four pairs, among histories where that pair was not measured, the assigned results have the wrong correlation. With `r` the probability that the pair is not measured, `r * |E_unperformed - E_Born| >= (|S| - 2)/4`.
   - The class of histories in which that pair is not measured is an event of the initial data, up to a null set.

So the Born correlations are exact for every measured pair, and for at least one pair they fail where it is not measured. The quantum state and observables fix a lower bound on the failure. No choice of response functions can remove it.

## How it follows from the hypothesis
1. Local determinism gives an account. On histories with settings `(k, l)`, almost surely `F(k, lam) = A` and `G(l, lam) = B`. Quantum statistics therefore make the performed correlation equal to the Born correlation (`performed_corr`).
2. The assigned results are defined on all histories. Integrating the pointwise CHSH bound over the whole ensemble gives an absolute value of at most 2 (`chsh`).
3. Each full-ensemble correlation splits as `q * E_performed + r * E_unperformed` with `q + r = 1` (`total`, `mass`). Both classes have positive probability (`perf_ne`, `unperf_ne`).
4. By 1 and 3, the full correlation minus the Born one equals `r * (E_unperformed - E_Born)` (`dev`).
5. The actual violation transfers to the Born correlations (`corr_q`). The four deviations must bridge the gap `|S| - 2`, so one of them is at least a quarter of it (`arith`).
6. Initial data fix the settings, so the class where that pair is unmeasured is an initial-data event (`init_event`).

## Why the hypothesis is needed
`needs` uses a world with the same quantum statistics and the same Bell violation, but with a constant hidden variable. With setting `0`, the outcome `A` takes both values with positive probability, so no function of the local setting and the hidden variable gives it. No local account exists, and Result fails.

```lean
open MeasureTheory

section ResultDefs
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

/-- `F, G` give the actual outcomes from the local setting and the hidden variable. -/
def Account (T : BellTest Ω μ) (F : Fin T.mA × ℝ → Bool) (G : Fin T.mB × ℝ → Bool) : Prop :=
  Measurable F ∧ Measurable G ∧ (∀ᵐ ω ∂μ, T.A ω = F (T.a ω, T.lam ω)) ∧
    (∀ᵐ ω ∂μ, T.B ω = G (T.b ω, T.lam ω))

/-- Histories in which the pair of settings `(i, j)` is actually measured. -/
def performed (T : BellTest Ω μ) (i : Fin T.mA) (j : Fin T.mB) : Set Ω :=
  {ω | T.a ω = i ∧ T.b ω = j}

/-- Frequency, within the class `C` of histories, of the results that the account assigns
to the measurement `(i, j)`, whether or not it is performed. -/
def cfObs (T : BellTest Ω μ) (F : Fin T.mA × ℝ → Bool) (G : Fin T.mB × ℝ → Bool)
    (i : Fin T.mA) (j : Fin T.mB) (C : Set Ω) (x y : Bool) : ℝ :=
  μ.real ({ω | F (i, T.lam ω) = x ∧ G (j, T.lam ω) = y} ∩ C) / μ.real C

/-- Correlation of the assigned results within the class `C`. -/
def cfCorr (T : BellTest Ω μ) (F : Fin T.mA × ℝ → Bool) (G : Fin T.mB × ℝ → Bool)
    (i : Fin T.mA) (j : Fin T.mB) (C : Set Ω) : ℝ :=
  ∑ x : Bool, ∑ y : Bool, sgn x * sgn y * cfObs T F G i j C x y

/-- Born rule correlation. -/
def qCorr (T : BellTest Ω μ) (i : Fin T.mA) (j : Fin T.mB) : ℝ :=
  ∑ x : Bool, ∑ y : Bool, sgn x * sgn y * born T.ψ (proj (T.OA i) x) (proj (T.OB j) y)

/-- Born rule CHSH value. -/
def qS (T : BellTest Ω μ) (i i' : Fin T.mA) (j j' : Fin T.mB) : ℝ :=
  qCorr T i j + qCorr T i j' + qCorr T i' j - qCorr T i' j'

end ResultDefs

/-- A local account of the outcomes exists in some test violating CHSH; every such account is
exactly quantum on performed measurements, and for one pair wrong by at least a fixed amount
when unperformed, in a class of histories singled out by the initial data. -/
def Result (w : World) : Prop :=
  ∃ e : w.Exp,
    (∃ F G, Account (w.test e) F G) ∧
    ∃ (i i' : Fin (w.test e).mA) (j j' : Fin (w.test e).mB),
      2 < |qS (w.test e) i i' j j'| ∧
      ∀ F G, Account (w.test e) F G →
        (∀ k l, cfCorr (w.test e) F G k l (performed (w.test e) k l) = qCorr (w.test e) k l) ∧
        ∃ k l, (k = i ∨ k = i') ∧ (l = j ∨ l = j') ∧
          (∃ V : Set ℝ, MeasurableSet V ∧
            ∀ᵐ ω ∂w.μ, (w.init ω ∈ V ↔ ω ∈ (performed (w.test e) k l)ᶜ)) ∧
          (|qS (w.test e) i i' j j'| - 2) / 4 ≤
            w.μ.real (performed (w.test e) k l)ᶜ *
              |cfCorr (w.test e) F G k l (performed (w.test e) k l)ᶜ - qCorr (w.test e) k l|
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:

**Match.** The bullets agree with Result clause by clause.
- Existence of an account, `|qS| > 2`, exactness on every performed pair, the `r`-weighted bound, and the initial-data event are all present, with the right quantifiers (one test, every account, one pair that may depend on the account).
- "Wrong" is justified, because the bound is strictly positive. This also forces `r > 0`, so there is no 0/0 convention problem.
- "Four of its settings" is safe. A Born CHSH value above 2 in absolute value forces `i ≠ i'` and `j ≠ j'`.
- "Assigned" results for unperformed measurements are only `F(k, lam)` evaluated at another setting with `lam` held fixed. Result gives them no dynamical or interventional meaning, and the text should not be read that way. In the superdeterminism literature, whether those counterfactual histories are physically possible at all is the contested point.

**From wild.** The result is Bell/CHSH read backwards, in four steps:
1. For any ±1-valued functions `F, G` of `lam`, the full-ensemble correlations obey |CHSH| ≤ 2. This is known mathematics.
2. The setting-conditioned correlations are assumed to be Born, and Born is above 2.
3. So for some pair the conditioned and unconditioned correlations differ by at least `(|S| - 2)/4` (triangle inequality over four terms).
4. The identity `E_full - E_perf = r (E_unperf - E_perf)` renames "the conditioned and full ensembles differ" as "unperformed results miss Born".

Reasons for NO:
- **It restates the hypothesis.** "The assigned correlation differs between performed and unperformed histories" is a witness that the distribution of `lam` depends on the settings. That is the failure of measurement independence, the wild premise itself. Only its size is added, and that size comes from elementary CHSH arithmetic.
- **The dependence clause does no work.** `¬ SettingIndependent` is not used in any of the six listed steps. It is already implied, in the violating test, by local determinism, quantum statistics and violation (Bell's theorem). The hypothesis enters as "local account + Born statistics + violation", the premises of Bell's theorem without independence.
- **The superdeterministic clause is decorative.** `FixedByInitialData` is used only to rewrite the unperformed class as an initial-data event. That is immediate from settings being a function of `init`: V is the preimage under `s` of the pairs other than `(k, l)`. `World` does not enforce "past of all the tests" either, and the satisfying model takes `init` to be the identity on the whole history.
- **Only one test is used.** The universal quantifier over tests is instantiated at the single violating one.
- **The `needs` world does not isolate the wild part.** It fails because no local account exists at all (constant `lam`), so Result's first conjunct fails. It shows that local determinism is needed for Result. It does not show that initial-data fixing of the settings is needed, nor does it test the setting dependence apart from locality.

I checked no proof steps, per the instructions.

**Novelty.** I did not find the exact statement: `r * |E_unperf - E_Born| ≥ (|S| - 2)/4` for every local account, with the unperformed class being an initial-data event. The ingredients are standard and the neighbours are close, so this is a weak NOT FOUND.

Searches covered:
- counterfactual/unperformed outcomes missing Born statistics under superdeterminism
- Sen–Valentini nonequilibrium superdeterministic models
- performed versus unperformed correlations with a `(S-2)/4` bound
- Hall/Friedman relaxed measurement independence
- Larsson–Gill conditional versus common ensembles

Closest items (from search summaries unless noted):
- Hall, https://arxiv.org/abs/1007.5518, and Friedman et al., https://arxiv.org/abs/1809.01307: quantitative trade-off between measurement dependence and CHSH violation. Closest in substance.
- Larsson–Gill, https://arxiv.org/abs/quant-ph/0312035: modified CHSH bounds when each setting pair has its own ensemble.
- Emmerson, "Bell–CHSH Under Setting-Dependent Selection", https://www.mdpi.com/2624-960X/8/1/8: total-variation bounds on CHSH inflation under setting-dependent acceptance. Probably the nearest inequality. The page returned 403, so I could not compare the formula. If it has the four-term deviation bound, only the performed/unperformed repackaging here is different.
- Hance, https://arxiv.org/abs/1909.06608 (v6 HTML, checked by an automated page query): counterfactual restriction and Bell. It reported no such quantitative bound.
- Palmer, https://arxiv.org/abs/2308.11262: conspiratorial versus non-conspiratorial superdeterminism. Full text not read (PDF unreadable, ar5iv redirect not followed).
- Sen–Valentini, https://arxiv.org/abs/2003.11989: nonequilibrium extensions and marginal-independence. Full text not read.
- Measurement-dependence cost, https://arxiv.org/abs/2007.11903: mutual-information cost of superdeterministic models.

**Verdict:** not worth keeping. It is a correctly described quantitative corollary of CHSH, in which the superdeterministic content is either implied, decorative or restated.
