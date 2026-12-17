# In superdeterminism, the initial data fix the whole Bell-test record, and settings and system cannot come from independent sources

- Hypothesis: #2 Superdeterminism ([file](../../hypotheses/002-superdeterminism.md), [Lean](../../formal/H002.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [002-in-superdeterminism-the-initial-data-fix-the-whole-bell-test-try2.lean](002-in-superdeterminism-the-initial-data-fix-the-whole-bell-test-try2.lean)

## Result

In every world that satisfies the hypothesis, and for every Bell test `e` in it, two things hold:

1. **The whole record is fixed in advance.** The full record of the test is the pair of settings (a, b) and the pair of outcomes (A, B). Almost surely, this record is a measurable function Φ of the initial data of the universe. So the record is more than correlated with the past: both outcomes are already contained in the initial data before the experiment runs.

2. **No independent sources.** Let u and v be two functions of the initial data that are statistically independent. For example, u could be the part that later becomes the quasar photons that drive the setting choices, and v the part that later becomes the lab source that prepares the system. Then two things cannot both be true: that the settings are almost surely a measurable function of u alone, and that the hidden variable is almost surely a measurable function of v alone. Put simply, a cosmic Bell test whose setting source and system source come from independent parts of the initial data is ruled out. For superdeterminism to hold, every such split of the early universe must be correlated.

## How it follows from the hypothesis

1. (`record_fixed`) `LocalDeterministic` gives A = F(a, λ) and B = G(b, λ) almost everywhere. `FixedByInitialData` gives (a, b) = s(init) and λ = h(init) almost everywhere. Substituting the second pair into the first gives (a, b, A, B) = Φ(init), where Φ(r) = (s(r).1, s(r).2, F(s(r).1, h(r)), G(s(r).2, h(r))). Φ is measurable because each of its parts is.
2. (`no_indep_sources`) Suppose (a, b) = f(u(init)) and λ = g(v(init)) almost everywhere, with u(init) and v(init) independent. Take any measurable S and any setting pair (i, j). Then:
   - the event {λ ∈ S, a = i, b = j} agrees, up to a null set, with {u ∈ f⁻¹{(i,j)}, v ∈ g⁻¹S};
   - the event {λ ∈ S} agrees with {v ∈ g⁻¹S} up to a null set, and {a = i, b = j} agrees with {u ∈ f⁻¹{(i,j)}} up to a null set;
   - because the two sources are independent, the joint probability factorises.

   The result is exactly `SettingIndependent`, which contradicts the clause `¬ SettingIndependent` in the hypothesis.
3. (`main`) Apply steps 1 and 2 to every test, using the per-test clauses of `Hypothesis`.

## Why the hypothesis is needed

Consider the world `wConst`. It has the same ensemble and the same Bell test as the frozen model, but its initial data are constant (`init = 0`). Part 1 of the Result fails there. If the record were a function of a constant, the settings would almost surely equal one fixed pair (c₁, c₂). Every BellTest has at least two settings per side, so some i ≠ c₁ exists. The event {a = i, b = c₂} would then be null, which contradicts `settings_pos` (`not_const_settings`). So the Result fails once the settings are not fixed by the initial data. Only the superdeterministic part of the hypothesis guarantees it.

```lean
open MeasureTheory

/-- Two functions `u`, `v` of the initial data are statistically independent sources. -/
def IndepSources (w : World) (u v : ℝ → ℝ) : Prop :=
  ∀ S T : Set ℝ, MeasurableSet S → MeasurableSet T →
    w.μ.real {ω | u (w.init ω) ∈ S ∧ v (w.init ω) ∈ T} =
      w.μ.real {ω | u (w.init ω) ∈ S} * w.μ.real {ω | v (w.init ω) ∈ T}

/-- In every Bell test: (1) the complete record (settings and outcomes) is a measurable
function of the initial data; (2) the settings and the hidden variable cannot be driven by
two statistically independent parts of the initial data. -/
def Result (w : World) : Prop :=
  ∀ e : w.Exp,
    (∃ Φ : ℝ → Fin (w.test e).mA × Fin (w.test e).mB × Bool × Bool, Measurable Φ ∧
      ∀ᵐ ω ∂w.μ, ((w.test e).a ω, (w.test e).b ω, (w.test e).A ω, (w.test e).B ω) =
        Φ (w.init ω)) ∧
    (∀ u v : ℝ → ℝ, IndepSources w u v →
      ∀ f : ℝ → Fin (w.test e).mA × Fin (w.test e).mB, Measurable f →
      ∀ g : ℝ → ℝ, Measurable g →
        ¬ ((∀ᵐ ω ∂w.μ, ((w.test e).a ω, (w.test e).b ω) = f (u (w.init ω))) ∧
           (∀ᵐ ω ∂w.μ, (w.test e).lam ω = g (v (w.init ω)))))
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
**MATCH.** The two numbered statements in the English do follow the Lean `Result`. The prose around them claims more than the Lean proves.
- "For superdeterminism to hold, every such split of the early universe must be correlated" is wrong. The Lean says only one thing: if u and v are independent, the settings cannot be a measurable function of u alone while λ is a measurable function of v alone. It does not say that every split of the initial data is correlated.
- "A cosmic Bell test whose setting source and system source come from independent parts of the initial data is ruled out" also claims too much. In real cosmic Bell tests the settings depend on the quasar photons and also on local apparatus and the lab environment. The Lean only rules out the idealised case where the settings depend on u *alone* and λ on v *alone*.
- "Both outcomes are already contained in the initial data" sounds like a physical claim, but here it is only formal. `init` is any measurable function. In the witness model `init = id`, so the "initial data" is just the whole history. Part 1 is then empty: a function of ω is a function of ω.
- The English refers to `wConst` and `not_const_settings`, which are not in the supplied code. The code has `notAlways` with a different construction, so that part of the argument cannot be checked against the source.

**FROM_WILD.**
- Part 1 needs only `LocalDeterministic` and `FixedByInitialData`. These are assumptions about determinism, and the proof just substitutes one function into another. It never uses Bell violation, quantum statistics or ¬SettingIndependent. Any deterministic world with local response functions satisfies Part 1, including the trivial one.
- Part 2 is the contrapositive of the definition of `SettingIndependent`. If the settings are a measurable function of u and λ is a measurable function of v, with u and v independent, then the settings and λ are independent. That is a textbook fact: measurable functions of independent random variables are independent. The wild clause ¬SettingIndependent is used only to contradict it directly. Restated: "if setting independence fails, the settings and λ do not come from independent sources." That is a reformulation, not a consequence.
- Neither part uses `QuantumStatistics` or `BellViolation`. So the result does not depend on the part of the hypothesis that makes superdeterminism interesting, namely reproducing quantum violations.

**NOVELTY.** This is well known. The violation of measurement (statistical) independence is *defined* as a correlation between λ and the settings. The point that this requires a common cause in the past of both, and so rules out independent sources, is the motivation behind cosmic Bell tests (Gallicchio, Friedman & Kaiser 2014; Handsteiner et al. 2017; Rauch et al. 2018, arXiv:1808.05966). Bell's own "free variables" discussion and Hall's work on relaxing measurement independence (PRL 2010) make the same point. Hossenfelder & Palmer (arXiv:1912.06462) state outright that superdeterminism means λ and the settings are correlated through their common past. Search: "measurement independence violation requires common cause settings hidden variables independent sources initial conditions superdeterminism Hall". It returned the standard literature and nothing that suggests this result is new.

**Verdict:** do not keep it. Part 1 is a function composition and Part 2 restates the hypothesis. The English oversells both as constraints on cosmic Bell tests.

Sources:
- [Superdeterminism (Wikipedia)](https://wikipedia.com/wiki/Superdeterminism)
- [arXiv:1809.01307](https://arxiv.org/pdf/1809.01307)
- [Superdeterministic hidden-variables models I, arXiv:2003.11989](https://ar5iv.arxiv.org/html/2003.11989)
- [What does the world look like according to superdeterminism? arXiv:2009.13908](https://ar5iv.labs.arxiv.org/html/2009.13908)
- [Determinism, superdeterminism, and measurement independence in Bell-type setups, arXiv:2612.04518](https://arxiv.org/pdf/2612.04518)
- [Bell Meets General Philosophers of Science: Reassessing Measurement Independence, arXiv:2509.14458](https://arxiv.org/pdf/2509.14458)
