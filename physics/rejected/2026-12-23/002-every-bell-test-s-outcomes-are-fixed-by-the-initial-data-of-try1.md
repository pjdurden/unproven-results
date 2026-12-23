# Every Bell test's outcomes are fixed by the initial data of the universe

- Hypothesis: #2 Superdeterminism ([file](../../hypotheses/002-superdeterminism.md), [Lean](../../formal/H002.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [002-every-bell-test-s-outcomes-are-fixed-by-the-initial-data-of-try1.lean](002-every-bell-test-s-outcomes-are-fixed-by-the-initial-data-of-try1.lean)

## Result

Take a world that satisfies the superdeterminism hypothesis. In every Bell test in that world, both outcomes are fixed by the initial data alone. There is one measurable map `O` from initial data to outcome pairs such that, for almost every history, `(A, B) = O(init)`.

This includes the test that violates CHSH. Its outcomes, and not just its settings and hidden variable, are fixed by data lying in the past of every choice made in the experiment. No experimental act changes what will be recorded, because the record is a function of the universe's initial condition.

## How it follows from the hypothesis

1. Local determinism gives measurable maps `F` and `G` with `A = F(a, λ)` and `B = G(b, λ)` almost everywhere.
2. Being fixed by initial data gives measurable maps `s` and `h` with `(a, b) = s(init)` and `λ = h(init)` almost everywhere.
3. Set `O(r) = (F((s r).1, h r), G((s r).2, h r))`. This is measurable because it is built from measurable maps by composition and pairing.
4. Intersect the four almost-everywhere events with `filter_upwards`. On that event, rewrite `A` and `B` using step 1. Then replace `λ` by `h(init)` and replace `a` and `b` by the two components of `s(init)`. This gives `(A, B) = O(init)` almost everywhere.
5. Steps 1 to 4 work for an arbitrary test `T`. Applying them to every test `e` in a world satisfying the hypothesis proves `Result`.

## Why the hypothesis is needed

The counterexample world `w0` uses the same 80-weight ensemble and the same quantum test as the model `sat`. The only change is that its initial data are constant: `init = 0`.

- Suppose the outcomes were fixed by these initial data. Then `(A, B)` would equal the constant pair `O 0` almost surely.
- Now take settings `(0, 0)` and outcomes `(!(O 0).1, (O 0).2)`. That event lies inside the null set where `(A, B) ≠ O 0`, so it has measure 0.
- But its actual probability is `wtN/80`, and every weight is at least 1, so the probability is at least `1/80`. This is a contradiction.

So `Result` really fails in some world. What makes it hold is the deterministic, superdeterministic content of the hypothesis. Local determinism alone is not enough, and neither is control of the settings by initial data alone. Only together do they fix the outcomes.

```lean
open MeasureTheory

/-- The outcomes of a Bell test are a measurable function of given initial data. -/
def OutcomesFixedBy {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {I : Type}
    [MeasurableSpace I] (init : Ω → I) (T : BellTest Ω μ) : Prop :=
  ∃ O : I → Bool × Bool, Measurable O ∧ ∀ᵐ ω ∂μ, (T.A ω, T.B ω) = O (init ω)

/-- In every Bell test of the world, the outcomes are fixed by the initial data. -/
def Result (w : World) : Prop := ∀ e : w.Exp, OutcomesFixedBy w.init (w.test e)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
**1. MATCH fails.** The formal `Result` only says that for every test there is a measurable `O` with `(A,B) = O(init)` almost everywhere. The English write-up claims more than that:
- **"Local determinism alone is not enough, and neither is control of the settings by initial data alone."** Nothing proves this. `notAlways` breaks the whole hypothesis in one place, through its `¬SettingIndependent` conjunct (the constant `lam` there makes setting independence hold). The separate counterexample for `Result` uses `init = 0`, which falsifies `FixedByInitialData`. No model satisfies just one of the two conjuncts while `Result` fails. Those two minimality claims are asserted, not shown. (They are probably true, but they are not what Lean checked.)
- **"Data lying in the past of every choice."** `World.init` is just a measurable map ℝ→ℝ. Nothing in the formalism encodes causal or temporal order.
- **"No experimental act changes what will be recorded."** This is interpretive and has no formal counterpart.
- **"What makes it hold is the … superdeterministic content."** This is false for the formal proof: `¬SettingIndependent` and `QuantumStatistics` are never used.

**2. FROM_WILD fails.** The proof uses only two conjuncts, `LocalDeterministic` and `FixedByInitialData`, and they are combined by plain function composition: O = (F∘(s₁,h), G∘(s₂,h)). Those conjuncts are determinism and modelling assumptions written into the hypothesis's own wording. They are not the wild part. The wild part is the setting/hidden-variable correlation together with reproducing the quantum statistics, and it is never used. Result holds the same way in any classical deterministic world where settings and hidden variables are functions of the initial state, whether or not there are Bell violations or setting dependence. "If A = F(a,λ) and (a,λ) = g(init), then A = F∘g(init)" is basic measurability and says nothing about physics. In effect it restates "determinism + local HV."

**3. NOVELTY: known.** Superdeterminism is by definition a deterministic theory where everything, outcomes included, is fixed by the initial conditions. Hossenfelder and Palmer present it as a deterministic theory more fundamental than QM that gives up Statistical Independence. That outcomes follow from initial data is the premise of that literature, not a result. Search: "superdeterminism measurement outcomes determined by initial conditions of the universe Hossenfelder Palmer". The results returned the paper's summaries, not a verbatim line about outcomes being fixed by initial data, but that is the standard textbook meaning of determinism.

Verdict: not worth keeping. The result is a trivial corollary of the determinism assumptions, and the write-up overclaims what was proved.

Sources:
- [Rethinking Superdeterminism, arXiv:1912.06462](https://arxiv.org/abs/1912.06462v2)
- [ar5iv HTML version](https://ar5iv.arxiv.org/html/1912.06462)
- [Frontiers in Physics PDF](https://www.frontiersin.org/journals/physics/articles/10.3389/fphy.2020.00139/pdf)
- [ORA Oxford record](https://ora.ox.ac.uk/objects/uuid:95fdf72b-168f-49dc-a1d2-7fec5cf51535)
