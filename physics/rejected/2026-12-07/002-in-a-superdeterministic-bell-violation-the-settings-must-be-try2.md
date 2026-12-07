# In a superdeterministic Bell violation, the settings must be correlated with the predetermined answers themselves

- Hypothesis: #2 Superdeterminism ([file](../../hypotheses/002-superdeterminism.md), [Lean](../../formal/H002.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [002-in-a-superdeterministic-bell-violation-the-settings-must-be-try2.lean](002-in-a-superdeterministic-bell-violation-the-settings-must-be-try2.lean)

## Result

Every world that satisfies the hypothesis contains a Bell test with two properties:

1. It has a local deterministic model. There are measurable response functions `F` and `G` such that, almost surely, `A = F(a, λ)` and `B = G(b, λ)`.
2. For **every** such local model, the *instruction set* `τ(ω) = (i ↦ F(i, λ(ω)), j ↦ G(j, λ(ω)))` is statistically dependent on the pair of settings. The instruction set is the full table of answers the system would give to each possible setting.

The hypothesis only says that the settings are not independent of `λ`. That dependence could run through a part of `λ` that never affects an outcome, such as a stored copy of the setting. The Result rules this out. The correlation must reach the finite part of `λ` that determines outcomes, which is the instruction table, and this holds in every local deterministic representation of the test.

## How it follows from the hypothesis

1. From `Hypothesis w`, take a test `e` whose statistics violate CHSH (`BellViolation`). `LocalDeterministic` for that test supplies `F` and `G`, which gives the first part of the Result.
2. For the second part, take any local model `(F, G)` and assume the instruction set is independent of the settings. The event `{A=x, B=y, a=i, b=j}` equals `{F(i,λ)=x, G(j,λ)=y, a=i, b=j}` up to a null set, by the almost-sure equalities (`obs_local`).
3. That event is `{τ ∈ S, a=i, b=j}` with `S = {t | t.1 i = x ∧ t.2 j = y}`. Independence factorises its measure, and `settings_pos` allows division by the setting probability. So `P(x,y|i,j) = P(F(i,λ)=x ∧ G(j,λ)=y)`, a single distribution shared by all setting pairs.
4. Splitting into disjoint pieces gives `E(i,j) = P(F_i = G_j) − P(F_i ≠ G_j)`, and these two probabilities add to 1 (`eq_split`, `ne_split`, `eq_ne_one`, `corr_local`).
5. For Booleans, `{F_{i'} ≠ G_{j'}} ⊆ {F_i ≠ G_j} ∪ {F_i ≠ G_{j'}} ∪ {F_{i'} ≠ G_j}`, and the same inclusion holds with `=` in place of `≠`. The union bound and linear arithmetic then give `|CHSH| ≤ 2` (`chsh_bool`, `local_indep_chsh`).
6. This contradicts the violation from step 1. So the instruction set cannot be independent of the settings.

## Why the hypothesis is needed

The Result asserts that a test exists with a local deterministic model, and that every such model has setting-dependent instructions. Without the hypothesis, no such test need exist. In `emptyWorld` no Bell test takes place, so `Result` is false there (`needs`). The proof uses the wild parts of the hypothesis:
- **Local determinism** supplies the response functions.
- **The violation in a locally deterministic test** forces the instruction set to be correlated with the settings.

Together they strengthen `¬SettingIndependent` from "some dependence on `λ`" to "dependence on the predetermined answers, in every local model."

```lean
open MeasureTheory

section ResultDefs
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The instruction set carried by the system: the answer it would give to every setting. -/
def instr (T : BellTest Ω μ) (F : Fin T.mA × ℝ → Bool) (G : Fin T.mB × ℝ → Bool) (ω : Ω) :
    (Fin T.mA → Bool) × (Fin T.mB → Bool) :=
  (fun i => F (i, T.lam ω), fun j => G (j, T.lam ω))

/-- `(F, G)` is a local deterministic model of the test. -/
def LocalModel (T : BellTest Ω μ) (F : Fin T.mA × ℝ → Bool) (G : Fin T.mB × ℝ → Bool) :
    Prop :=
  Measurable F ∧ Measurable G ∧ (∀ᵐ ω ∂μ, T.A ω = F (T.a ω, T.lam ω)) ∧
    (∀ᵐ ω ∂μ, T.B ω = G (T.b ω, T.lam ω))

/-- The instruction set is statistically independent of the settings. -/
def InstructionIndependent (T : BellTest Ω μ) (F : Fin T.mA × ℝ → Bool)
    (G : Fin T.mB × ℝ → Bool) : Prop :=
  ∀ (S : Set ((Fin T.mA → Bool) × (Fin T.mB → Bool))) (i : Fin T.mA) (j : Fin T.mB),
    μ.real {ω | instr T F G ω ∈ S ∧ T.a ω = i ∧ T.b ω = j} =
      μ.real {ω | instr T F G ω ∈ S} * μ.real {ω | T.a ω = i ∧ T.b ω = j}

end ResultDefs

def Result (w : World) : Prop :=
  ∃ e : w.Exp, (∃ F G, LocalModel (w.test e) F G) ∧
    ∀ F G, LocalModel (w.test e) F G → ¬ InstructionIndependent (w.test e) F G
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**MATCH.** The English says what `Result` says, and nothing more. `Result` asks for one test that has a local deterministic model `(F, G)`, and requires that in every such model the instruction table `τ = (F(·,λ), G(·,λ))` is not independent of the setting pair `(a, b)`. Some small points, none of which change my answer:
- The headline, "the settings must be correlated with the predetermined answers themselves", is exactly `¬InstructionIndependent`.
- `InstructionIndependent` ranges over all sets `S` without asking that they be measurable. That is harmless here because the instruction space is finite.
- The `emptyWorld` / `needs` remark only shows that `Result` is not trivially true. It says nothing about whether the hypothesis is doing real work.

**FROM_WILD: NO.** The proof is Bell's theorem in its CHSH / instruction-set form, written as a contrapositive:
- Local determinism plus measurement independence gives |CHSH| ≤ 2. This is Bell 1964, CHSH 1969, and Fine 1982, who showed that a joint distribution over instruction sets is equivalent to the CHSH bound holding.
- So any locally deterministic test that violates CHSH must have instruction sets that depend on the settings.

The proof uses only two parts of `Hypothesis`: `LocalDeterministic`, which supplies F and G, and `BellViolation`.
- It never uses the defining superdeterministic clause, `¬SettingIndependent`.
- It never uses `FixedByInitialData`, the initial-data part.
- `QuantumStatistics` is used only through its consequence, the violation.

So the "wild" content is just "local deterministic + CHSH violation", and Bell's theorem already tells you that combination needs measurement dependence. The result is the textbook statement of how superdeterminism gets around Bell, not a consequence of superdeterminism.

The claimed strengthening adds nothing new. Saying the dependence must reach the outcome-relevant part of λ rather than some irrelevant copy is standard. Bell-type derivations only ever need independence for the outcome-determining part of λ, and models that relax measurement independence work by correlating exactly that part with the settings (Brans 1988; Hall 2010). The "every representation" quantifier holds automatically, because each local model gives the same contrapositive.

**NOVELTY: KNOWN.** This is the standard measurement-independence loophole. Hall (PRL 2010, arXiv:1007.5518) builds explicit local deterministic models in which the hidden-variable distribution depends on the settings, and measures how much independence they give up (1/3 for a maximal CHSH violation). Later work measures the same cost as mutual information between λ and the settings. One search turned up nothing that presents this as a new result.

**Verdict: do not keep.** It is correctly formalised, but it is Bell's theorem restated, and it does not depend on the hypothesis's distinctive content.

Sources:
- [Hall, local deterministic model relaxing measurement independence (arXiv:1007.5518)](https://www.arxiv.org/pdf/1007.5518v2)
- [Measurement dependence in a Bell inequality from hidden-variable dynamics (arXiv:2307.07655)](https://arxiv.org/html/2307.07655v2)
- [Is Bell inequality violated once measurement independence is relaxed? (arXiv:1403.4417)](https://arxiv.org/pdf/1403.4417)
- [arXiv:1809.01307](https://arxiv.org/pdf/1809.01307)
- [Bell Meets General Philosophers of Science: Reassessing Measurement Independence (arXiv:2509.14458)](https://arxiv.org/pdf/2509.14458)
- [Contextuality or nonlocality; what would John Bell choose today? (arXiv:2202.09639)](https://arxiv.org/pdf/2202.09639)
- [Toy model of measurement dependence (ar5iv 2307.07655)](https://ar5iv.labs.arxiv.org/html/2307.07655)
