# In every Bell test, every physical source that fixes the settings is correlated with the hidden variable, and the initial data are such a source

- Hypothesis: #2 Superdeterminism ([file](../../hypotheses/002-superdeterminism.md), [Lean](../../formal/H002.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [002-in-every-bell-test-every-physical-source-that-fixes-the-sett-try3.lean](002-in-every-bell-test-every-physical-source-that-fixes-the-sett-try3.lean)

## Result
Take any Bell test in a superdeterministic world, whether or not it violates CHSH. Call a real random variable `R` a *setting source* when the setting pair `(a, b)` is almost surely a measurable function of `R`. Examples are a quasar photon's colour, a random-number generator's seed, an experimenter's brain state, or the initial data of the universe. The result says two things:

1. The initial data of the universe are a setting source for the test.
2. No setting source is statistically independent of the measured system's hidden variable `λ`.

So a "cosmic Bell test" can push the conspiracy back as far as it likes, but it cannot remove it. Whatever produces the settings, at any depth in the past, is already correlated with the system being measured. This holds in every test of the world, including tests whose statistics obey CHSH, where Bell's theorem by itself demands nothing.

## How it follows from the hypothesis
1. Fix a test `e`. From `Hypothesis` we get `FixedByInitialData w.init (w.test e)` and `¬ SettingIndependent (w.test e)`.
2. The first clause gives a measurable `s` with `(a, b) = s(init)` almost surely. So `init` is a setting source, which is part 1 of `Result`.
3. For part 2, let `R` be a setting source with `(a, b) = f(R)` almost surely, and suppose `R` is independent of `λ`. Fix a measurable set `s` of `λ`-values and a setting pair `(i, j)`, and let `t = f⁻¹{(i,j)}`. This set is measurable because `f` is measurable and singletons are measurable.
4. Almost surely, `{a = i ∧ b = j}` equals `{R ∈ t}`, and `{λ ∈ s ∧ a = i ∧ b = j}` equals `{R ∈ t ∧ λ ∈ s}`. Sets that agree almost surely have the same measure.
5. Independence of `R` and `λ` factorises `μ{R ∈ t ∧ λ ∈ s}` as `μ{R ∈ t} · μ{λ ∈ s}`. Rewriting with step 4 gives `μ{λ ∈ s ∧ a = i ∧ b = j} = μ{λ ∈ s} · μ{a = i ∧ b = j}`. That is `SettingIndependent`, which contradicts step 1.

## Why the hypothesis is needed
Without the superdeterministic clause, the result fails even in a world that keeps quantum statistics and local determinism. In the world `mkWorld (fun _ => 0)`, the hidden variable is constant. The identity map on histories is a setting source, and a constant `λ` is independent of everything. So the identity is a setting source independent of `λ`, and `Result` fails (`needs`). Bell's theorem alone cannot give the result either: it says nothing about tests without a CHSH violation, and the statement concerns every test.

```lean
open MeasureTheory

section ResultDefs
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

/-- `R` is a source of the settings: the setting pair is almost surely a measurable
function of `R`. -/
def SettingSource (T : BellTest Ω μ) (R : Ω → ℝ) : Prop :=
  Measurable R ∧ ∃ f : ℝ → Fin T.mA × Fin T.mB, Measurable f ∧
    ∀ᵐ ω ∂μ, (T.a ω, T.b ω) = f (R ω)

/-- Statistical independence of two real random variables. -/
def IndepRV (μ : Measure Ω) (R L : Ω → ℝ) : Prop :=
  ∀ S1 S2 : Set ℝ, MeasurableSet S1 → MeasurableSet S2 →
    μ.real {ω | R ω ∈ S1 ∧ L ω ∈ S2} = μ.real {ω | R ω ∈ S1} * μ.real {ω | L ω ∈ S2}

end ResultDefs

/-- In every Bell test the initial data are a source of the settings, and no source of the
settings is independent of the hidden variable of the measured system. -/
def Result (w : World) : Prop :=
  ∀ e : w.Exp, SettingSource (w.test e) w.init ∧
    ∀ R : ℝ → ℝ, SettingSource (w.test e) R → ¬ IndepRV w.μ R (w.test e).lam
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English claims more than `Result` proves.
  - "Every *physical* source" is wrong. `SettingSource` is any measurable real random variable from which (a, b) is a.s. a measurable function. That includes trivial ones, like `init` or (a, b) encoded as a real number. Nothing in the definition is physical.
  - "Correlated" is wrong. `¬IndepRV` means statistical dependence, which is weaker than correlation: dependent variables can have zero correlation.
  - The gloss "a cosmic Bell test can push the conspiracy back but cannot remove it" is a reading of the result, not something `Result` states. It has nothing to say about cosmic Bell tests or how far back the dependence reaches.
- **FROM_WILD.** The result restates the hypothesis's own definition through an elementary measure-theory fact.
  - The fact: if R is independent of λ and (a, b) = f(R) a.s., then (a, b) is independent of λ, because measurable functions of independent variables are independent.
  - The contrapositive is the proof. ¬SettingIndependent (one of the defining conjuncts of `Hypothesis`) implies that no setting source is independent of λ.
  - Part 1 just unpacks the conjunct `FixedByInitialData`.
  - The proof uses none of the wild content: local determinism, quantum statistics and Bell violation are never touched.
  - The "Why the hypothesis is needed" counterexample only shows that the conjunct ¬SettingIndependent is needed. Of course it is, since the result is a restatement of that conjunct. The extension to "every test, even CHSH-obeying ones" holds only because `Hypothesis` posits ¬SettingIndependent for every test by fiat. It is not a consequence.
- **NOVELTY.** This is the standard point about measurement independence.
  - The literature already says that if settings are fixed by some earlier variable, violating statistical independence means that variable must be correlated with λ.
  - Cosmic Bell tests only move the place where the correlation could come from; they do not remove it. Hossenfelder & Palmer say this explicitly: such experiments "do not – cannot – rule out Superdeterminism."
  - The 2025 paper (arXiv:2509.23047) and the 2023 taxonomy (arXiv:2309.12293) treat violation of statistical independence as the defining feature, and note that claims about cosmic Bell tests are often overstated.
  - Search: "measurement independence violation any source of settings correlated hidden variables superdeterminism cosmic Bell test".
- **Verdict:** not worth keeping. It is a tautological restatement of the definition of superdeterminism, presented with physical language it does not earn.

Sources:
- [Rethinking Superdeterminism (arXiv:1912.06462)](https://arxiv.org/pdf/1912.06462)
- [Cosmic Bell test with quasars (arXiv:1808.05966)](https://arxiv.org/pdf/1808.05966.pdf)
- [Cosmic Bell test, Milky Way stars (arXiv:1611.06985)](https://arxiv.org/pdf/1611.06985v2)
- [Taxonomy for Physics Beyond Quantum Mechanics (arXiv:2309.12293)](https://arxiv.org/pdf/2309.12293)
- [From statistical dependence to the space of possible superdeterministic theories (arXiv:2509.23047)](https://arxiv.org/pdf/2509.23047)
- [PBS NOVA: The universe made me do it](https://www.pbs.org/wgbh/nova/article/the-universe-made-me-do-it)
