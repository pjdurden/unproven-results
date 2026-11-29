# Under superdeterminism, the setting choices in every Bell test depend statistically on the initial data

- Hypothesis: #2 Superdeterminism ([file](../../hypotheses/002-superdeterminism.md), [Lean](../../formal/H002.lean))
- Date: 2026-11-29
- Status: REJECTED
- Lean: [002-under-superdeterminism-the-setting-choices-in-every-bell-tes-try1.lean](002-under-superdeterminism-the-setting-choices-in-every-bell-tes-try1.lean)

## Result
In every world that satisfies the hypothesis, Bell tests take place. In each one, the joint choice of settings `(a, b)` is not statistically independent of the universe's initial data `init`. Some measurable event `S` in the initial data and some setting pair `(i, j)` break the product rule:

P(init ∈ S, a = i, b = j) ≠ P(init ∈ S) · P(a = i, b = j).

The proof shows more than this. Some event in the initial data has probability strictly between 0 and 1, and on that event one particular setting pair is chosen almost surely. So someone who knew the initial data could predict an experimenter's "free" choice better than chance, yet no single choice is certain in advance.

## How it follows from the hypothesis
1. The `BellViolation` part of the hypothesis provides a test, so the set of tests `w.Exp` is nonempty.
2. Fix any test `T`. The `FixedByInitialData` part gives a measurable map `s` with `(a, b) = s(init)` almost surely.
3. Each side has at least two settings, so we can choose `i0 ≠ i1` and `j0`. Let `S = s⁻¹{(i0, j0)}`. This set is measurable because `s` is measurable.
4. Almost surely, `init ∈ S` holds exactly when `(a, b) = (i0, j0)`. So the sets `{init ∈ S ∧ a = i0 ∧ b = j0}` and `{init ∈ S}` both equal `C = {a = i0 ∧ b = j0}` up to a null set. All three therefore have the same measure `c`.
5. If the settings were independent of the initial data, we would get `c = c · c`.
6. `settings_pos` gives `c > 0`. It also gives that `D = {a = i1 ∧ b = j0}` has positive measure `d`. Since `i0 ≠ i1`, the sets `C` and `D` are disjoint, so `c + d ≤ 1` and therefore `c < 1`.
7. When `0 < c < 1`, the product `c · (1 − c)` is positive, which contradicts `c = c · c`.

## Why the hypothesis is needed
Take the finite model that matches quantum statistics, but make the initial data a constant (`init := 0`). The Bell tests are still all there. Any event about a constant is either certain or impossible, so the product rule holds for every `S`, and `Result` fails (`needs`). The dependence on initial data therefore comes from the superdeterministic requirement that the initial data fix the settings. It does not follow from the mere existence of Bell tests.

```lean
open MeasureTheory

/-- The settings of a test are statistically independent of the given initial data. -/
def InitIndependent {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {I : Type}
    [MeasurableSpace I] (init : Ω → I) (T : BellTest Ω μ) : Prop :=
  ∀ S : Set I, MeasurableSet S → ∀ (i : Fin T.mA) (j : Fin T.mB),
    μ.real {ω | init ω ∈ S ∧ T.a ω = i ∧ T.b ω = j} =
      μ.real {ω | init ω ∈ S} * μ.real {ω | T.a ω = i ∧ T.b ω = j}

/-- Bell tests occur, and in every one of them the choice of settings is statistically
dependent on the initial data of the universe. -/
def Result (w : World) : Prop :=
  w.Exp.Nonempty ∧ ∀ e : w.Exp, ¬ InitIndependent w.init (w.test e)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
**1. MATCH fails.** The English text claims more than `Result` states, and it gets the counterexample wrong.
- **Extra claim.** `Result` only says the product rule fails for some `S` and some `(i, j)`. The English adds that some event has probability strictly between 0 and 1, that a setting pair is fixed almost surely on that event, and that someone could "predict better than chance". These extras are side facts from the proof. `Result` does not contain them.
- **The "needs" model is described wrongly.** The English says the countermodel sets `init := 0`. In the Lean, `notAlways` uses `mkWorld (fun _ => 0)`, and that argument is `t`, the **hidden variable** `lam`. `init` stays the identity `fun r => r`. The Hypothesis fails there because `lam` is constant, so `SettingIndependent` holds. But the settings are still a nonconstant function of `init`, so `Result` **holds** in that model. The English sentence "Result fails" is therefore false.
- **The title is misleading.** "Under superdeterminism, the setting choices depend on the initial data" suggests superdeterminism is the cause. The cause is plain determinism (point 2).

**2. FROM_WILD fails.** The proof uses only three things:
- the first half of `FixedByInitialData`: `(a, b) = s(init)` almost surely;
- `settings_pos` plus the requirement of at least 2 settings, which are structural modelling assumptions;
- `BellViolation`, used only to show that `Exp` is nonempty.

The proof never uses the wild parts: setting dependence of the hidden variable (`¬SettingIndependent`), `LocalDeterministic`, `QuantumStatistics`, or the CHSH violation as an actual violation. The whole argument is a standard fact: a random variable that is a measurable function of `X` and is not almost surely constant is not independent of `X` (take `S = s⁻¹{(i0, j0)}`, which gives `c = c²` with `0 < c < 1`). This holds in *any* deterministic world where experimenters' choices vary, including ordinary classical physics with no Bell violations and no superdeterminism. The theorem is about determinism, not superdeterminism, and the Hypothesis serves mostly as decoration. The paper's own "needs" model confirms this. Removing the wild clause does not make `Result` fail; the model fails the Hypothesis while `Result` still holds.

**3. NOVELTY: KNOWN and trivial.** In a deterministic universe, settings are fixed by initial conditions. The superdeterminism literature (Hossenfelder–Palmer) treats this as background. It separates that point from the substantive claim, which is that the hidden variables `λ` and the settings are correlated (violation of Statistical Independence). Palmer, Hossenfelder and Hance also explicitly distinguish trivial determinism-induced dependence from the Statistical Independence that matters for Bell's theorem. I found no paper that states this exact lemma, but it is elementary probability, not a physics result.

**Verdict: not worth keeping.** If you want a result worth testing, it should actually use `¬SettingIndependent` together with `LocalDeterministic`, `QuantumStatistics` and the CHSH violation. One example would be a quantitative lower bound on the measurement-dependence distance needed to reach a given CHSH value (Hall-type bounds), though that is also known.

Sources:
- [Hossenfelder & Palmer 2019, arXiv:1912.06462](https://arxiv.org/pdf/1912.06462v1)
- [Palmer, Hossenfelder, Hance, arXiv:2108.07292](https://arxiv.org/pdf/2108.07292v1)
- [Statistical independence and superdeterminism (PhilSci)](https://philsci-archive.pitt.edu/26764/1/Statistical_independence_and_superdeterminism.pdf)
- [Waegell & McQueen 2025, arXiv:2509.23047](https://arxiv.org/html/2509.23047v1)
- [Waegell 2026, arXiv:2604.00311](https://arxiv.org/html/2604.00311)
- [Hossenfelder & Palmer, Front. Phys. 8:139](https://publikationen.ub.uni-frankfurt.de/opus4/files/53529/fphy-08-00139.pdf)
