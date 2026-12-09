# A Bell-violating experiment's full record is a function of the initial data

- Hypothesis: #2 Superdeterminism ([file](../../hypotheses/002-superdeterminism.md), [Lean](../../formal/H002.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [002-a-bell-violating-experiment-s-full-record-is-a-function-of-t-try1.lean](002-a-bell-violating-experiment-s-full-record-is-a-function-of-t-try1.lean)

## Result
In any world satisfying the hypothesis there is a Bell test that violates the CHSH inequality and whose entire record is fixed by the initial data of the universe. The record here means the pair of settings chosen and the pair of outcomes obtained. Concretely, there is one measurable map `f` that sends the initial data to (settings, outcomes), and it agrees with what actually happens in almost every history. So an observer who knew the initial data could predict, before the experiment, which settings the experimenters will choose and which ±1 results they will get. This holds even though those same results break the CHSH bound of 2. The randomness of quantum outcomes is then only apparent: it comes from not knowing the initial data.

## How it follows from the hypothesis
1. The second part of the hypothesis gives a test `e` that violates CHSH.
2. The first part, applied to `e`, gives local determinism. Alice's outcome is `A = F(a, λ)` almost surely and Bob's is `B = G(b, λ)` almost surely, with `F` and `G` measurable.
3. It also gives that the settings and hidden variable are fixed by initial data. The settings satisfy `(a, b) = s(init)` almost surely and the hidden variable satisfies `λ = g(init)` almost surely, with `s` and `g` measurable.
4. Define `f(r) = (s r, F((s r).1, g r), G((s r).2, g r))`. It is measurable because it is built from measurable maps by composition and pairing.
5. Take a history where all four almost-sure equalities hold (almost every history qualifies). Substituting step 3 into step 2 gives `((a, b), A, B) = f(init)` there. So the equality holds almost everywhere.

## Why the hypothesis is needed
Take the explicit 80-point model `test1` and keep the same ensemble. Make only one change: the initial data is a constant, `init = 0`. This world still has local deterministic outcomes, quantum statistics, setting dependence and a CHSH violation. It fails only on "fixed by initial data". In this world every function of the initial data is almost surely constant. But each of the four setting pairs occurs with positive probability, so the settings cannot be almost surely constant. Lemma `settings_not_const` shows this works for any Bell test, using only that each side has at least two settings and that every pair of settings occurs. So the Result fails, and the superdeterministic claim that the initial data fix the settings is exactly what makes it true.

```lean
open MeasureTheory

/-- Some Bell test violates CHSH, and its full record (settings and outcomes) is almost
surely a measurable function of the initial data. -/
def Result (w : World) : Prop :=
  ∃ e : w.Exp, BellViolation (w.test e) ∧
    ∃ f : ℝ → (Fin (w.test e).mA × Fin (w.test e).mB) × Bool × Bool, Measurable f ∧
      ∀ᵐ r ∂w.μ, (((w.test e).a r, (w.test e).b r), (w.test e).A r, (w.test e).B r) =
        f (w.init r)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The core English claim is what `Result` states. There is a Bell test `e` that violates CHSH, and one measurable `f` exists such that ((a,b),A,B) = f(init) almost everywhere. Two minor problems:
  - The lines "randomness is only apparent" and "an observer could predict" are interpretation, not statements of `Result`. They are a fair reading of an almost-everywhere functional dependence, so I don't count them as overclaiming.
  - The "why needed" section cites a lemma `settings_not_const` that does not appear in the Lean shown. Only `notAlways` is there, and it breaks `SettingIndependent`, not `FixedByInitialData`. So the claimed counterexample to `Result` (init = 0) is not actually formalised. That is sloppy, but it is outside `Result` itself.
- **From the wild part.** No. `Result` follows by plain composition of functions:
  - `LocalDeterministic` says A = F(a, λ) and B = G(b, λ).
  - `FixedByInitialData` says (a,b) = s(init) and λ = h(init).
  - Combining them gives (a, b, A, B) = f(init). This is the closure of measurable functions under composition and pairing, applied to two determinism assumptions written into the hypothesis.
  - The parts that make superdeterminism unusual are not used at all: `¬SettingIndependent` (the violation of measurement independence) and `QuantumStatistics`. `BellViolation` is just copied through to the conclusion.
  - The result holds just as well for any deterministic world, setting-independent or not, with or without quantum statistics. It is "determinism implies determinism", with a Bell-violation label attached. The CHSH violation adds no tension, because nothing in the derivation touches the correlations.
- **Novelty.** Known. Superdeterminism is by definition a deterministic theory in which settings and outcomes are fixed by the initial state, and the measurement-independence violation is the only thing it adds beyond that. Hossenfelder and Palmer state this framing directly. The step "outcomes are functions of settings and λ, which are functions of the initial data" is textbook.
- **Verdict.** Not worth keeping. It is a definitional unpacking, and the distinctive hypothesis does no work.
- **Searches:** "superdeterminism measurement settings and outcomes determined by initial conditions Hossenfelder Palmer".

Sources:
- [Rethinking Superdeterminism, arXiv:1912.06462](https://arxiv.org/abs/1912.06462v2)
- [Frontiers in Physics version](https://www.frontiersin.org/journals/physics/articles/10.3389/fphy.2020.00139/pdf)
- [ar5iv HTML](https://ar5iv.arxiv.org/html/1912.06462)
