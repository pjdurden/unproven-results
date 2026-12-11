# No setting source independent of the hidden variable can fix the settings of any Bell test

- Hypothesis: #2 Superdeterminism ([file](../../hypotheses/002-superdeterminism.md), [Lean](../../formal/H002.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [002-no-setting-source-independent-of-the-hidden-variable-can-fix-try3.lean](002-no-setting-source-independent-of-the-hidden-variable-can-fix-try3.lean)

## Result
In a superdeterministic world, take any Bell test and any physical variable R that is statistically independent of that test's hidden variable λ. R could be quasar light, a random number generator or the record of a human decision. Then the setting pair cannot be, even almost surely, a measurable function of R. This applies to every test in the world, including tests that show no Bell violation.

This is a no-go result for "cosmic" Bell tests. It does not say that an independent source fails only to remove the conspiracy. It says no source that is independent of λ can be what chooses the settings at all. Any device that actually sets the analyzers has to be correlated with the measured system's hidden variable.

## How it follows from the hypothesis
1. (`real_congr`) Two events that are equal almost surely have the same probability.
2. (`indep_of_source`, E1) Suppose the setting pair equals g(R) almost surely, for a measurable g. Then for every Borel set s and every setting pair (i, j), the event {λ ∈ s, a = i, b = j} equals {λ ∈ s, R ∈ g⁻¹{(i, j)}} up to a null set.
3. (`indep_of_source`, E3) In the same way, {a = i, b = j} equals {R ∈ g⁻¹{(i, j)}} up to a null set. The set g⁻¹{(i, j)} is measurable because g is measurable and singletons in a finite product are measurable.
4. Because R is independent of λ, the probability of {λ ∈ s, R ∈ g⁻¹{(i,j)}} factorises. Steps 1 to 3 carry this back to P(λ ∈ s, a = i, b = j) = P(λ ∈ s) P(a = i, b = j). That is measurement independence of the test.
5. (`main`) The hypothesis says every test is setting dependent (¬ SettingIndependent). Step 4 contradicts this, so no such g exists.

## Why the hypothesis is needed
The proof uses the core claim of superdeterminism: settings are never independent of the hidden variables, in every test. Local determinism, quantum statistics and Bell violation alone do not give the result for tests without a violation.

In the world `mkWorld (fun _ => 0)`, the hidden variable is constant, so it is independent of every variable. Take R to be the history code itself and g to be its decoding into the setting pair. Then the settings are exactly g(R), and R is independent of λ, so the Result fails (`needs`).

```lean
open MeasureTheory

/-- `X` and `Y` are statistically independent under `μ`. -/
def IndepOf {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (X Y : Ω → ℝ) : Prop :=
  ∀ U V : Set ℝ, MeasurableSet U → MeasurableSet V →
    μ.real {ω | X ω ∈ U ∧ Y ω ∈ V} = μ.real {ω | X ω ∈ U} * μ.real {ω | Y ω ∈ V}

/-- In every Bell test, no variable `R` independent of the hidden variable can determine
(almost surely, through a measurable rule `g`) the pair of settings. -/
def Result (w : World) : Prop :=
  ∀ (e : w.Exp) (R : ℝ → ℝ), IndepOf w.μ (w.test e).lam R →
    ¬ ∃ g : ℝ → Fin (w.test e).mA × Fin (w.test e).mB, Measurable g ∧
      ∀ᵐ ω ∂w.μ, ((w.test e).a ω, (w.test e).b ω) = g (R ω)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
**Match.** The English statement matches the Lean `Result`. For every test, and for every R with `IndepOf μ lam R`, the Lean says there is no measurable g with (a, b) = g(R) almost surely. That holds even for tests with no Bell violation. Talk of quasars, RNGs and human choices is just interpretation. "Any device that actually sets the analyzers has to be correlated with λ" is a fair reading: a device output D that fixes the settings can't be independent of λ. Calling it a "no-go result for cosmic Bell tests" is rhetoric, but it doesn't claim anything the Lean doesn't state.

**Why it doesn't come from the wild part.** The proof shows that if the settings are a.s. g(R) and R is independent of λ, then the settings are independent of λ. That is the textbook fact that a measurable function of an independent variable is itself independent, applied to almost-sure equality. From the hypothesis it uses only the conjunct ¬SettingIndependent. The result is just the contrapositive of that fact, combined with that one premise.

The other ingredients play no part: local determinism, FixedByInitialData, quantum statistics and Bell violation are all unused. So the "wild" content (hidden variables reproducing quantum statistics and Bell violations) does nothing. The step taken from the hypothesis is the definition of superdeterminism, a violation of measurement independence, restated as "the settings aren't a function of anything independent of λ."

The `needs` counterexample only shows that a premise has to be there. It doesn't show any depth. The hypothesis is used in a trivial, definitional way, so the answer is NO.

**Physics.** Nothing new here. Hossenfelder and Palmer (arXiv:1912.06462) say directly that in superdeterminism the settings are correlated with the hidden variables, whatever the setting source is. They also argue that cosmic Bell tests (arXiv:1808.05966) can't rule this out, because it isn't a conspiracy confined to the source. The literature on relaxing measurement independence treats C_MD > 0 as exactly this condition: Hall 2010/2011, and Friedman et al. 2019 (https://asfriedman.physics.ucsd.edu/Papers/Friedman+2019a.pdf). So "no λ-independent source can fix the settings" restates what everyone already accepts, with a probability lemma added.

**Search.** I searched once for "measurement independence violation settings function of source independent of hidden variable implies measurement independence Hall". I found no paper stating this exact lemma, presumably because it's too trivial to write down. The content is fully implicit in the measurement-independence literature, so I'm calling it KNOWN.

**Verdict:** don't keep it. It's a correct but trivial restatement.

Sources:
- https://arxiv.org/abs/1912.06462
- https://arxiv.org/abs/1808.05966
- [Friedman et al. 2019, relaxed Bell inequalities / C_MD](https://asfriedman.physics.ucsd.edu/Papers/Friedman+2019a.pdf)
- [arXiv 2206.06196 (definition of measurement independence)](https://web3.arxiv.org/pdf/2206.06196)
- [arXiv 1809.01307 (Hall's M1/M2 parameters)](https://arxiv.org/pdf/1809.01307)
- [arXiv 2509.14458, Reassessing Measurement Independence](https://arxiv.org/pdf/2509.14458)
