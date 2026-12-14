# In a superdeterministic world, randomness independent of the initial data cannot affect any Bell test

- Hypothesis: #2 Superdeterminism ([file](../../hypotheses/002-superdeterminism.md), [Lean](../../formal/H002.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [002-in-a-superdeterministic-world-randomness-independent-of-the-try2.lean](002-in-a-superdeterministic-world-randomness-independent-of-the-try2.lean)

## Result
Suppose a world satisfies the hypothesis. Let Z be any measurable random quantity on the ensemble of histories that is statistically independent of the universe's initial data. Examples are a "cosmic" random number generator, quasar photons, or an experimenter's coin. Then in every Bell test, the full record (setting pair, outcome pair) is statistically independent of Z. For every measurable set s, every setting pair (i, j) and every outcome pair (x, y):

P(Z ∈ s, a = i, b = j, A = x, B = y) = P(Z ∈ s) · P(a = i, b = j, A = x, B = y).

So no source of randomness that is independent of the initial data can steer the settings or change the outcome statistics in any way. Selecting or conditioning runs on such a source leaves every observed statistic unchanged, including any Bell violation. In this sense, a cosmic Bell test whose randomness really is independent of the initial data has no effect on the experiment.

## How it follows from the hypothesis
1. `FixedByInitialData` gives measurable maps S and H with (a, b) = S(init) and λ = H(init) almost surely.
2. `LocalDeterministic` gives measurable maps F and G with A = F(a, λ) and B = G(b, λ) almost surely.
3. Combining 1 and 2 (`rec_ae`): for each (i, j, x, y) there is a measurable set t of initial data, namely t = {r | S r = (i,j), F((S r).1, H r) = x, G((S r).2, H r) = y}. The event {a = i, b = j, A = x, B = y} agrees almost surely with {init ∈ t}. The set t is measurable because it is built from preimages of singletons under measurable maps.
4. So the event {Z ∈ s} ∩ {record = (i,j,x,y)} agrees almost surely with {Z ∈ s} ∩ {init ∈ t}. Sets that are equal almost everywhere have equal measure (`real_congr`).
5. Because Z is independent of init, P(Z ∈ s, init ∈ t) = P(Z ∈ s) · P(init ∈ t). Applying step 3 again turns P(init ∈ t) back into the probability of the record.

## Why the hypothesis is needed
In the world `wC` the initial data are constant. Everything else is the Bell test from the model: local deterministic outcomes that reproduce quantum statistics with a CHSH violation. Since init is constant, every Z is independent of it. Take Z to be the identity, i.e. the history itself. The event "Z says the settings are (0,0)" has probability 20/80. Its intersection with the record (0,0,true,true) has probability 8/80, which is not (20/80)(8/80). So Result fails. The proof of `main` uses the superdeterministic clause (settings and hidden variable are fixed by the initial data) together with local determinism.

```lean
open MeasureTheory

/-- `Z` is statistically independent of the initial data of the universe. -/
def IndepOfInit (w : World) (Z : ℝ → ℝ) : Prop :=
  ∀ s t : Set ℝ, MeasurableSet s → MeasurableSet t →
    w.μ.real {ω | Z ω ∈ s ∧ w.init ω ∈ t} =
      w.μ.real {ω | Z ω ∈ s} * w.μ.real {ω | w.init ω ∈ t}

def Result (w : World) : Prop :=
  ∀ Z : ℝ → ℝ, Measurable Z → IndepOfInit w Z →
    ∀ (e : w.Exp) (i : Fin (w.test e).mA) (j : Fin (w.test e).mB) (x y : Bool) (s : Set ℝ),
      MeasurableSet s →
      w.μ.real {ω | Z ω ∈ s ∧ (w.test e).a ω = i ∧ (w.test e).b ω = j ∧
          (w.test e).A ω = x ∧ (w.test e).B ω = y} =
        w.μ.real {ω | Z ω ∈ s} *
          w.μ.real {ω | (w.test e).a ω = i ∧ (w.test e).b ω = j ∧
            (w.test e).A ω = x ∧ (w.test e).B ω = y}
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**MATCH.** The mathematical part of the English claim is exactly what `Result` says. For any measurable Z that is independent of `init`, every test e, every (i, j, x, y) and every measurable s, the joint probability of {Z ∈ s} and the record factorises. The remarks about selecting or conditioning runs on Z are immediate consequences of that factorisation, so they don't add anything new. Two caveats:
- The title "In a superdeterministic world…" suggests the result depends on superdeterminism. It doesn't (see FROM_WILD).
- The examples (quasar photons, an experimenter's coin) are misleading. In any world where this hypothesis holds, those sources are physical systems inside the universe, so they are themselves fixed by the initial data and are not independent of `init`. Inside the model, a Z independent of `init` is something outside the physics, such as a label on the ensemble. The statement is correct but the examples overstate what it covers. This is a framing problem, not a mismatch with the formal statement, so I said YES.

**FROM_WILD.** The proof uses only `FixedByInitialData` and `LocalDeterministic`. Together these say the record (a, b, A, B) is almost surely a measurable function of `init`. After that, the result is the standard fact that a measurable function of X is independent of anything that is independent of X. The parts of the hypothesis that make superdeterminism unusual are not used at all:
- `¬SettingIndependent`, which is the measurement-dependence clause
- `QuantumStatistics`
- `BellViolation`

A world where Laplacian determinism holds, with no Bell violation and with settings independent of λ, satisfies the same conclusion. "Everything is determined by the initial data, so nothing independent of the initial data is correlated with anything" is ordinary determinism plus elementary probability. The counterexample `wC` only shows that some determinism assumption is needed, not that superdeterminism is. Physically, the result also does nothing to the cosmic Bell test argument. Superdeterminists already claim the quasar photons are correlated with the initial data, so this rules out nothing they defend.

**NOVELTY.** The mathematical core (functions of independent variables are independent) is textbook. The physical point, that in superdeterministic models the settings are fixed by the initial conditions, is standard in the literature; the cited Hossenfelder–Palmer paper (arXiv:1912.06462) is an example. My one web search didn't find this exact formulation in print, but it is too trivial to count as new. Verdict: not worth keeping as a result about superdeterminism.

Sources:
- [What does the world look like according to superdeterminism? (arXiv:2009.13908)](https://ar5iv.labs.arxiv.org/html/2009.13908)
- [Superdeterministic hidden-variables models I (arXiv:2003.11989)](https://ar5iv.arxiv.org/html/2003.11989)
- [arXiv:2604.00311 (superdeterminism and contextuality)](https://arxiv.org/html/2604.00311v1)
- [arXiv:2107.04761](https://arxiv.org/pdf/2107.04761v3)
- [Oxford ORA paper on superdeterminism](https://ora.ox.ac.uk/objects/uuid:95fdf72b-168f-49dc-a1d2-7fec5cf51535/files/swp988k11m)
