# Superdeterministic initial data pin every setting but stay blind to the distant setting

- Hypothesis: #2 Superdeterminism ([file](../../hypotheses/002-superdeterminism.md), [Lean](../../formal/H002.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [002-superdeterministic-initial-data-pin-every-setting-but-stay-b-try3.lean](002-superdeterministic-initial-data-pin-every-setting-but-stay-b-try3.lean)

## Result

Take any Bell test in a world that satisfies the hypothesis. Two things hold together.

1. **The initial data are as setting-dependent as possible.** Take two different setting pairs (i, j) and (i', j'). There is a measurable set S of initial data whose conditional probability is 1 given (i, j) and 0 given (i', j'). So the conditional laws of the initial data, one for each setting pair, are mutually singular.
2. **The parts of the initial data that decide outcomes ignore the distant setting.** Each outcome is a fixed function of the local setting and the initial data: A = F_A(a, ι) and B = F_B(b, ι), almost surely. The event {ι : F_A(i, ι) = x} has the same conditional probability given (i, j) as given (i, j'), whatever Bob chose. The same holds for Bob's events {ι : F_B(j, ι) = y} when Alice's setting changes.

So the conspiracy is complete but tuned. The initial data know the setting pair exactly. Yet every slice of them that decides a local outcome has the same statistics whatever the far side chose.

## How it follows from the hypothesis

1. **Outcomes as functions of initial data** (`main`, `hA`, `hB`).
   - Local determinism gives A = F(a, λ) almost surely.
   - "Fixed by initial data" gives λ = h(init) almost surely.
   - So A = F_A(a, init), where F_A(i, ι) = F(i, h(ι)).
   - Bob's side works the same way.
2. **Singular conditional laws** (`condI_sing`). Initial data fix the settings: (a, b) = s(init) almost surely. Let S = s⁻¹{(i, j)}.
   - Given (i, j), the event {init ∈ S} has full measure. The setting event has positive measure (`settings_pos`). So the ratio is 1.
   - Given (i', j') ≠ (i, j), the event is almost surely empty. So the ratio is 0.
3. **From initial-data events to outcome frequencies** (`condI_A`, `condI_B`). Fix the setting pair. Up to a null set, the event {F_A(i, init) = x} is the event {A = x}. So its conditional probability is the observed marginal P(A = x | i, j).
4. **The marginal equals a Born term** (`splitB`, `margA`). Split {A = x} by Bob's outcome, using disjoint measurable sets and finite additivity. Then apply quantum statistics to each piece.
5. **No-signalling of the Born rule** (`proj_add`, `bornNum_addQ`, `born_sumQ`).
   - The spectral projections satisfy proj(O, +) + proj(O, −) = 1.
   - The Born numerator is additive in each tensor factor.
   - So the marginal equals born(ψ, proj(O_A i, x), 1), which does not involve j.
   - Steps 3 to 5 give `nosigA`. The mirror argument gives `nosigB` (`splitA`, `margB`, `born_sumP`).

## Why the hypothesis is needed

The counterexample `sigWorld` uses the same ensemble as the model in the hypothesis file, with one change: Alice's outcome reports whether Bob chose setting 0.

Take any F_A that reproduces Alice's outcomes from (a, init). Its event {F_A(0, ι) = true} has conditional probability 20/80 ÷ 20/80 = 1 given (0, 0), and 0 given (0, 1). So the second part of Result fails.

Each part of the hypothesis does work:
- Without "fixed by initial data", no response function of the initial data needs to exist.
- Without local determinism, the outcomes need not be functions of the local setting and the hidden variable.
- Without quantum statistics, the response events can carry the distant setting, as `sigWorld` shows.

```lean
open MeasureTheory

/-- Conditional probability that the initial data lie in `S`, given the setting pair. -/
def condI {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {I : Type} (init : Ω → I)
    (T : BellTest Ω μ) (i : Fin T.mA) (j : Fin T.mB) (S : Set I) : ℝ :=
  μ.real {ω | init ω ∈ S ∧ T.a ω = i ∧ T.b ω = j} / μ.real {ω | T.a ω = i ∧ T.b ω = j}

/-- In every Bell test the conditional laws of the initial data for distinct setting pairs
are mutually singular, yet each outcome is a function of the local setting and the initial
data whose deciding events have conditional probabilities blind to the distant setting. -/
def Result (w : World) : Prop :=
  ∀ e : w.Exp,
    (∀ (i : Fin (w.test e).mA) (j : Fin (w.test e).mB) (i' : Fin (w.test e).mA)
        (j' : Fin (w.test e).mB), (i, j) ≠ (i', j') →
      ∃ S : Set ℝ, MeasurableSet S ∧ condI w.init (w.test e) i j S = 1 ∧
        condI w.init (w.test e) i' j' S = 0) ∧
    ∃ (FA : Fin (w.test e).mA × ℝ → Bool) (FB : Fin (w.test e).mB × ℝ → Bool),
      (∀ᵐ ω ∂w.μ, (w.test e).A ω = FA ((w.test e).a ω, w.init ω)) ∧
      (∀ᵐ ω ∂w.μ, (w.test e).B ω = FB ((w.test e).b ω, w.init ω)) ∧
      (∀ (i : Fin (w.test e).mA) (j j' : Fin (w.test e).mB) (x : Bool),
        condI w.init (w.test e) i j {ι | FA (i, ι) = x} =
          condI w.init (w.test e) i j' {ι | FA (i, ι) = x}) ∧
      (∀ (i i' : Fin (w.test e).mA) (j : Fin (w.test e).mB) (y : Bool),
        condI w.init (w.test e) i j {ι | FB (j, ι) = y} =
          condI w.init (w.test e) i' j {ι | FB (j, ι) = y})
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English matches Result. Part 1 (for any two different setting pairs, some measurable set S has conditional probability 1 under one and 0 under the other) is what "mutually singular conditional laws" means. Part 2 (response functions F_A(a, init) and F_B(b, init) exist almost surely, and their deciding events have conditional probabilities that ignore the distant setting) also matches the Lean. Phrases like "as setting-dependent as possible" and "conspiracy complete but tuned" are commentary, not extra mathematical claims.
- **From the wild part: no.** Neither half of Result depends on the wild part of the hypothesis.
  - Part 1 follows only from the modelling clause `FixedByInitialData`: (a, b) = s(init) almost surely, together with `settings_pos`. Any deterministic model where settings are functions of the initial data gives this. Measurement dependence is not needed.
  - Part 2 is local determinism composed with λ = h(init), plus the no-signalling property of the Born rule (proj(O,+) + proj(O,−) = 1, so the marginal does not depend on the distant setting). That is textbook quantum mechanics. It also holds in ordinary quantum theory and in any model that reproduces quantum statistics.
  - `¬SettingIndependent` is never used, and neither is `BellViolation`. The "Why the hypothesis is needed" section lists the three clauses that matter (fixed-by-init, local determinism, quantum statistics) and leaves out the superdeterministic one. That confirms the wild part is decorative.
  - In short: deterministic settings give singular conditional laws, and quantum statistics give no-signalling. Both are standard and neither says anything about superdeterminism.
- **Novelty: known.** That superdeterministic or deterministic models fix the settings through the initial conditions, while quantum statistics stay non-signalling (parameter independence at the level of observed marginals), is standard in the measurement-dependence literature.
  - I ran one search: "superdeterminism measurement dependence no-signalling parameter independence deterministic initial conditions settings determined". It found the standard framing: superdeterminism is the rejection of statistical independence, and settings are fixed by the initial conditions.
  - I found nothing that presents this combination as new, and there is nothing new in it: the no-signalling half is a basic textbook fact about the Born rule.
- **Verdict: not worth keeping.** It is a restatement of the modelling assumptions plus Born-rule no-signalling, dressed in superdeterministic language.

Sources:
- [Superdeterminism – Wikipedia](https://en.wikipedia.org/wiki/Superdeterminism)
- [Rethinking Superdeterminism (Hossenfelder & Palmer)](https://ar5iv.arxiv.org/html/1912.06462)
- [What does the world look like according to superdeterminism?](https://arxiv.org/pdf/2009.13908)
- [The Last Loophole in Bell's Theorem? A prima facie problem with superdeterminism](https://arxiv.org/pdf/2410.05296)
- [Comment on "A Loophole of All 'Loophole-Free' Bell-Type Theorems"](https://arxiv.org/pdf/2008.00369)
- [Frontiers in Physics 2020, 00139](https://www.frontiersin.org/journals/physics/articles/10.3389/fphy.2020.00139/pdf)
