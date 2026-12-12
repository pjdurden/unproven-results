# Superdeterminism: initial data fix Bell outcomes that the settings cannot fix

- Hypothesis: #2 Superdeterminism ([file](../../hypotheses/002-superdeterminism.md), [Lean](../../formal/H002.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [002-superdeterminism-initial-data-fix-bell-outcomes-that-the-set-try3.lean](002-superdeterminism-initial-data-fix-bell-outcomes-that-the-set-try3.lean)

## Result
Take a world where superdeterminism holds. Then some Bell test has two properties at once:

1. Its pair of outcomes is (almost surely) a measurable function of the initial data of the universe.
2. That outcome pair is not (almost surely) a function of the two measurement settings, even if the function is allowed to see both settings at once.

So the initial data must carry information that decides the outcomes and is not contained in the settings. The conspiracy cannot run only through the choice of settings. Quantum randomness turns into ignorance about initial data, and that missing information is not about the settings.

## How it follows from the hypothesis
1. **Outcomes come from initial data** (`outcomes_fixed`). By `LocalDeterministic`, A = F(a, λ) and B = G(b, λ) almost surely. By `FixedByInitialData`, (a, b) = s(init) and λ = h(init) almost surely. Substituting gives (A, B) = Φ(init), where Φ(r) = (F(s(r).1, h(r)), G(s(r).2, h(r))). Φ is measurable because it is built from measurable maps.
2. **A settings function would make the statistics 0/1** (`obs_of_function`). Suppose (A, B) = Ψ(a, b) almost surely. Then the event {A=x, B=y, a=i, b=j} is almost surely equal to {a=i, b=j} when Ψ(i, j) = (x, y), and is null otherwise. Since `settings_pos` makes the denominator nonzero, P(x, y | i, j) is 1 or 0.
3. **No-signalling from the Born rule** (`bornNum_sum_A/B`, `born_sum_A/B`). The two spectral projections of a ±1 observable sum to the identity. By linearity of ⟨ψ, (P⊗Q)ψ⟩, summing Born probabilities over one side's outcome gives a value that does not depend on that side's observable.
4. **Locality is forced** (`key1`, `key2`). By `QuantumStatistics`, steps 2 and 3 combine: the first component of Ψ(i, j) does not depend on j, and the second does not depend on i.
5. **CHSH stays at most 2** (`hcorr` and the end of `no_settings_function`). Each correlation becomes E(i, j) = sgn f(i) · sgn g(j), with all values ±1. Checking all 16 cases of the four signs shows the CHSH combination is ±2, which contradicts `BellViolation`. So no such Ψ exists for the violating test, and step 1 applies to that same test.

## Why the hypothesis is needed
Part 1 needs both local determinism and the claim that initial data fix the settings and the hidden variable. Without these, nothing ties the outcomes to `init`. Part 2 needs quantum statistics together with an actual Bell violation. Classical statistics, or a test with no violation, can easily have outcomes fixed by the settings. In the world `wEmpty` no Bell test takes place, so `Result` fails there (`needs`).

```lean
open MeasureTheory

def Result (w : World) : Prop :=
  ∃ e : w.Exp,
    (∃ Φ : ℝ → Bool × Bool, Measurable Φ ∧
      ∀ᵐ ω ∂w.μ, ((w.test e).A ω, (w.test e).B ω) = Φ (w.init ω)) ∧
    ¬ ∃ Ψ : Fin (w.test e).mA × Fin (w.test e).mB → Bool × Bool,
      ∀ᵐ ω ∂w.μ, ((w.test e).A ω, (w.test e).B ω) = Ψ ((w.test e).a ω, (w.test e).b ω)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The two numbered claims match `Result` exactly: (A, B) is almost surely Φ(init) with Φ measurable, and there is no Ψ, measurable or not, that sees both settings with (A, B) almost surely equal to Ψ(a, b). The extra lines ("the conspiracy cannot run only through the choice of settings", "quantum randomness turns into ignorance about initial data") are commentary, not extra formal claims. Taken loosely, they don't go beyond what is proved. Note that `Result` puts both properties on the same violating test `e`, and the English says that too.
- **Not from the wild part, part 1.** "Outcomes are a function of init" is just two modelling definitions put together. `LocalDeterministic` gives A = F(a, λ). `FixedByInitialData` gives a, b and λ as functions of init. Substituting one into the other gives Φ. That part is true by definition.
- **Not from the wild part, part 2.** "Not a function of the settings" is standard Bell/Fine material. If Ψ existed, the statistics would be 0/1 (deterministic). Quantum statistics obey no-signalling (the Born marginals don't depend on the far setting). Deterministic no-signalling boxes are exactly the 16 local deterministic vertices, where CHSH ≤ 2. So any CHSH violation rules out Ψ. Stated even more simply: a CHSH violation is incompatible with outcomes that are deterministic functions of the settings alone.
- **The superdeterministic clause is unused.** The proof never uses `¬SettingIndependent`, which is the actual wild part (the measurement-independence violation). Superdeterminism matters only implicitly, because local determinism plus Bell violation already forces setting dependence. The result would hold equally for any deterministic hidden-variable model that reproduces a Bell violation, including nonlocal ones like Bohmian mechanics with its initial positions, with `LocalDeterministic` swapped for any determinism by init.
- **No new physics.** "Initial data carry information beyond the settings" is a weaker restatement of "the hidden variable is not trivial": it's just λ being non-constant. Hossenfelder–Palmer (arXiv:1912.06462) take this as a premise.
- **Verdict.** Not worth keeping. It's a correct formalisation of a textbook fact, with the novel hypothesis used only decoratively.
- **Search.** "deterministic no-signalling box local CHSH bound Fine theorem". It confirms the 16 deterministic no-signalling vertices are local and CHSH ≤ 2 (Fine 1982; Brunner et al. review).

Sources:
- [Bell nonlocality (Brunner et al.)](https://arxiv.org/pdf/1303.2849)
- [Non-local Boxes](https://arxiv.org/pdf/2504.06139)
- [No-signaling, perfect bipartite dichotomic correlations and local randomness](https://arxiv.org/pdf/1108.3926)
- [Violations of locality and free choice are equivalent resources in Bell experiments](https://arxiv.org/pdf/2105.09037)
- [Hossenfelder & Palmer, Rethinking Superdeterminism](https://arxiv.org/abs/1912.06462)
