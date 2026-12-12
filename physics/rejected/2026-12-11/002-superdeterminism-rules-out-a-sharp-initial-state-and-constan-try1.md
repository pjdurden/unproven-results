# Superdeterminism rules out a sharp initial state and constant hidden variables

- Hypothesis: #2 Superdeterminism ([file](../../hypotheses/002-superdeterminism.md), [Lean](../../formal/H002.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [002-superdeterminism-rules-out-a-sharp-initial-state-and-constan-try1.lean](002-superdeterminism-rules-out-a-sharp-initial-state-and-constan-try1.lean)

## Result

Take any world that satisfies the superdeterminism hypothesis. Then two things hold:

1. **The initial data vary.** The initial data of the universe are not almost surely equal to any single value. They must genuinely vary across the ensemble of histories.
2. **The hidden variables vary.** In every Bell test, the hidden variable of the measured system is not almost surely constant.

So a superdeterministic universe cannot start from one sharply fixed initial condition. It also cannot run its Bell tests on systems whose hidden variable is the same in every history. The correlation between settings and hidden variables has to be spread over a real statistical ensemble of initial data, and the hidden variable has to carry real randomness.

## How it follows from the hypothesis

1. A Bell violation occurs in some test `e`, so at least one test exists. The hypothesis says the settings of that test are fixed by initial data: there is a measurable `s` with `(a, b) = s(init)` almost surely.
2. Suppose `init = c` almost surely. Then `(a, b) = s(c)` almost surely. Because `2 ≤ mA`, there is a setting `i ≠ (s c).1`. Pick any `j`.
3. The event `a = i ∧ b = j` then fails almost surely, so it has measure zero. This contradicts `settings_pos`. Hence `init` is not almost surely constant (lemma `init_vary`).
4. Take any test and suppose its hidden variable satisfies `lam = c` almost surely. Fix a measurable set `S` and settings `i, j`:
   - If `c ∈ S`, the event `{lam ∈ S}` is almost surely the whole space, so its probability is 1. Its intersection with `{a = i ∧ b = j}` is almost surely equal to `{a = i ∧ b = j}`. The factorisation then holds as `P(a=i ∧ b=j) = 1 · P(a=i ∧ b=j)`.
   - If `c ∉ S`, the event `{lam ∈ S}` is null, and so is its intersection with the settings event. Both sides are 0.
5. Step 4 shows that a constant hidden variable is always setting independent. The hypothesis says every test is setting dependent, so the hidden variable cannot be almost surely constant (lemma `lam_vary`).
6. `main` applies steps 1 to 3 to the violating test and step 5 to every test.

## Why the hypothesis is needed

Without the hypothesis, the initial data can be any measurable function. The world `W0` is the model world from the frozen file with `init` replaced by the constant 0. It is a valid `World`, `init` is almost surely 0 in it, and so the Result fails there (`needs`).

The two halves of the Result use different parts of the hypothesis:
- The initial-data half uses the settings being fixed by initial data, plus the existence of a Bell test, which the violation guarantees.
- The hidden-variable half uses setting dependence, the defining feature of superdeterminism.

```lean
open MeasureTheory

/-- The initial data of the universe are not almost surely equal to any single value. -/
def InitialDataVary (w : World) : Prop :=
  ∀ c : ℝ, ¬ ∀ᵐ r ∂w.μ, w.init r = c

/-- In every Bell test the hidden variable is not almost surely constant. -/
def HiddenVarsVary (w : World) : Prop :=
  ∀ e : w.Exp, ∀ c : ℝ, ¬ ∀ᵐ r ∂w.μ, (w.test e).lam r = c

def Result (w : World) : Prop := InitialDataVary w ∧ HiddenVarsVary w
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** Both halves of Result say what the English says: InitialDataVary means `init` is not almost surely constant, and HiddenVarsVary means each test's `lam` is not almost surely constant. The closing lines go a little further than Result. "Real statistical ensemble" and "carry real randomness" are just ways of saying "not almost surely constant", and nothing more is proved. Since that adds no extra content, I count it as a match.
- **From the wild part: no.** Both halves are trivial.
  - *Initial data half.* This uses FixedByInitialData, plus `settings_pos` and `2 ≤ mA`, which are modelling conditions built into every `BellTest`. The point is that a constant `init` can't produce settings that vary with positive probability. That is true of any deterministic model in which settings are a function of the initial state. It has nothing to do with superdeterminism, locality or quantum statistics, and the Bell violation is used only to show that some test exists.
  - *Hidden variable half.* This is the textbook fact that an almost surely constant random variable is independent of every other random variable. So ¬SettingIndependent forces `lam` to vary. That is the contrapositive of an elementary lemma, applied to the definition of measurement dependence. It says nothing new about superdeterminism.
  - *Unused assumptions.* Neither half uses LocalDeterministic, QuantumStatistics or the CHSH violation. The parts of the hypothesis that make it "wild" do no work here; it is only used as a set of definitions.
- **Novelty.** "Measurement dependence means the distribution of λ depends on the settings" is the starting definition in the literature. It already implies that λ isn't degenerate, and that the correlation comes from initial conditions that differ from history to history. The search turned up nothing that states this as a result, because it is too elementary to state.
- **Verdict.** Not worth keeping. It is a correct, machine-checked tautology.

Sources:
- [Hossenfelder & Palmer, Rethinking Superdeterminism (arXiv:1912.06462)](https://arxiv.org/pdf/1912.06462v1)
- [Wikipedia: Superdeterminism](https://wikipedia.com/wiki/Superdeterminism)
- [Sen & Valentini, Superdeterministic hidden-variables models I (arXiv:2003.11989)](https://arxiv.org/pdf/2003.11989)
- [Sen & Valentini, II: conspiracy (arXiv:2003.12195)](https://arxiv.org/pdf/2003.12195)
- [Analysis of invariant-set theory in a hidden-variable setting (arXiv:2107.04761)](https://arxiv.org/pdf/2107.04761)
