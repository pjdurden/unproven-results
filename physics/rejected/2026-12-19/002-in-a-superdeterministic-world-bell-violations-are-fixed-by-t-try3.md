# In a superdeterministic world, Bell violations are fixed by the initial data, and anything the settings are computed from is correlated with the hidden variable

- Hypothesis: #2 Superdeterminism ([file](../../hypotheses/002-superdeterminism.md), [Lean](../../formal/H002.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [002-in-a-superdeterministic-world-bell-violations-are-fixed-by-t-try3.lean](002-in-a-superdeterministic-world-bell-violations-are-fixed-by-t-try3.lean)

## Result

Take any World that satisfies the hypothesis. Two things then hold.

1. **The outcomes are fixed in advance.** Some Bell test violates CHSH. In that test the outcome pair (A, B) is almost surely a measurable function Φ of the universe's initial data. So the initial data already contain both the settings and the outcomes of the violation, before the experiment exists.
2. **No setting source can be independent of the hidden variable.** Call X a setting source for a test if two conditions hold: X is a measurable real quantity of the history, and the setting pair (a, b) is almost surely a measurable function σ(X). Examples are a quasar's photon arrival times, the seed of a random number generator, or the initial data themselves. In every Bell test, every setting source X is statistically dependent on the hidden variable λ of the measured system. There are always measurable sets U and V with P(X ∈ U, λ ∈ V) ≠ P(X ∈ U) P(λ ∈ V).

This is what a cosmic Bell test runs into. The setting choice can be pushed as far back as you like, for example to quasar light emitted billions of years ago. Superdeterminism still forces that distant source to be correlated with the entangled pair's hidden variable. The correlation does not stay inside the lab: it reaches every physical variable that feeds the settings.

## How it follows from the hypothesis

1. Take any test. LocalDeterministic gives measurable maps F and G with A = F(a, λ) and B = G(b, λ) almost surely. FixedByInitialData gives measurable maps s and h with (a, b) = s(init) and λ = h(init) almost surely.
2. Define Φ(z) = (F((s z).1, h z), G((s z).2, h z)). Φ is measurable because it is built by composing and pairing measurable maps. Combining the four almost-sure identities gives (A, B) = Φ(init) almost surely (lemma `predetermined`).
3. The hypothesis supplies a test with a CHSH violation. Applying step 2 to that test gives the first conjunct.
4. For the second conjunct, let X be a setting source with map σ, and fix i and j. Let U = σ⁻¹{(i, j)}, which is measurable because σ is. Up to a null set, {X ∈ U} equals {a = i, b = j}, and {X ∈ U, λ ∈ S} equals {λ ∈ S, a = i, b = j}. So each pair of sets has the same measure (`measure_congr`).
5. Suppose X were independent of λ. Rewrite P(λ ∈ S, a = i, b = j) as P(X ∈ U, λ ∈ S), factor it using independence, and rewrite back. This gives P(λ ∈ S) P(a = i, b = j) for every measurable S and every i, j. That is SettingIndependent for the test, which the hypothesis forbids (lemma `source_corr`).

## Why the hypothesis is needed

Consider the World `mkWorld (fun _ => 0)`. It reproduces the quantum statistics and the CHSH violation, but its hidden variable is constant. In this world the identity map on histories is a setting source, because the settings are read off from the history. A constant λ is independent of every random variable, so the second conjunct fails (theorem `needs`). What rules this world out is the hypothesis's requirement that a local deterministic λ, fixed by the initial data, carry both the Bell violation and the setting dependence.

```lean
open MeasureTheory

/-- `X` is a setting source for `T`: the setting pair is (a.s.) computed from `X`. -/
def SettingSource {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (T : BellTest Ω μ)
    (X : Ω → ℝ) : Prop :=
  Measurable X ∧ ∃ σ : ℝ → Fin T.mA × Fin T.mB, Measurable σ ∧
    ∀ᵐ ω ∂μ, (T.a ω, T.b ω) = σ (X ω)

/-- Statistical independence of two real quantities of the history. -/
def Indep2 {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (X Y : Ω → ℝ) : Prop :=
  ∀ U V : Set ℝ, MeasurableSet U → MeasurableSet V →
    μ.real {ω | X ω ∈ U ∧ Y ω ∈ V} = μ.real {ω | X ω ∈ U} * μ.real {ω | Y ω ∈ V}

def Result (w : World) : Prop :=
  (∃ e : w.Exp, BellViolation (w.test e) ∧
    ∃ Φ : ℝ → Bool × Bool, Measurable Φ ∧
      ∀ᵐ r ∂w.μ, ((w.test e).A r, (w.test e).B r) = Φ (w.init r)) ∧
  ∀ e : w.Exp, ∀ X : ℝ → ℝ, SettingSource (w.test e) X → ¬ Indep2 w.μ X (w.test e).lam
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**1. MATCH.** The English matches Result, with two small overstatements.
- **Conjunct 1:** "some test violates CHSH and (A, B) = Φ(init) almost surely" is exactly what Result says.
- **Conjunct 2:** "every setting source is not Indep2 with λ, i.e. some measurable U, V break the factorization" is ¬Indep2, stated correctly.
- **Overstatement 1:** Sentences like "before the experiment exists" and "the correlation reaches every physical variable that feeds the settings" are interpretation. Lean says nothing about time order or physics. Here "setting source" only means (a, b) is almost surely σ(X) for some measurable σ.
- **Overstatement 2:** "Why the hypothesis is needed" says the counter-world is ruled out because a local deterministic λ has to "carry both the Bell violation and the setting dependence". In fact it fails only one conjunct, ¬SettingIndependent, since its λ is constant. The counterexample shows the setting-dependence conjunct is necessary. It does not show anything about local determinism.
- Neither point changes the formal content, so this passes.

**2. FROM_WILD: NO.** Result restates the hypothesis's assumptions after composing measurable maps.
- **Conjunct 1:** The Bell violation is assumed outright (∃ e, BellViolation). Φ is just F∘(s, h) paired with G∘(s, h), which is plugging FixedByInitialData into LocalDeterministic. Neither quantum statistics nor anything specifically superdeterministic is used. The same holds for any model where outcomes depend on (setting, λ) and both are functions of init. It is a measurability triviality.
- **Conjunct 2:** This is the contrapositive of an elementary fact: if X is independent of λ, then any measurable σ(X), including (a, b), is independent of λ. So ¬SettingIndependent forces ¬Indep2(X, λ). That is the hypothesis's own conjunct moved to a coarser σ-algebra.
- **The "cosmic Bell test" reading adds nothing.** "Setting source" carries no physics: no time, no spacelike separation, no causal structure. "Quasar light billions of years ago" plays no part in the proof.
- **The witness model shows how empty this is.** λ = tag(ω) simply encodes the outcome pair (x, y), and F, G ignore the setting entirely. "Local hidden variables reproduce Bell violations" therefore holds trivially by letting λ carry the answers.

**3. NOVELTY: KNOWN.** In the literature, "measurement independence fails" is the definition of superdeterminism / measurement dependence. That it passes to anything the settings are computed from, and that cosmic Bell tests only push the correlation further back without excluding it, is standard. See Hall's measurement-dependence work, Friedman–Guth–Hall–Kaiser–Gallicchio, and the cosmic Bell test papers. Search: "measurement dependence hidden variable correlated with any setting source cosmic Bell test superdeterminism Hall relaxing measurement independence".
- https://arxiv.org/pdf/1809.01307 (relaxed Bell inequalities with measurement dependence)
- https://www.hmc.edu/physics/wp-json/wp/v2/physics_publications/6451
- https://arxiv.org/pdf/1611.06985v2 (cosmic Bell test: the loophole is pushed back, not closed)
- https://arxiv.org/abs/1705.04140v1 (Hall-type measurement-dependent model consistent with the cosmic Bell test)
- https://en.wikipedia.org/wiki/Superdeterminism
- https://arxiv.org/pdf/2612.04518

**Verdict:** Not worth keeping. It is a restatement of the hypothesis's assumptions plus composition of measurable maps.
