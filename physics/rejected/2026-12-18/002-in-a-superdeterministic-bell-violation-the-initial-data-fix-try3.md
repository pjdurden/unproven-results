# In a superdeterministic Bell violation the initial data fix the outcomes but the settings do not

- Hypothesis: #2 Superdeterminism ([file](../../hypotheses/002-superdeterminism.md), [Lean](../../formal/H002.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [002-in-a-superdeterministic-bell-violation-the-initial-data-fix-try3.lean](002-in-a-superdeterministic-bell-violation-the-initial-data-fix-try3.lean)

## Result

Take a world where superdeterminism holds. Then some Bell test in it has all three of these properties at once:

1. **The initial data fix the outcomes.** There is a measurable map Φ from the initial data to outcome pairs such that, almost surely, (A, B) = Φ(init).
2. **The settings do not fix the outcomes.** No function Ψ of the setting pair (a, b) gives (A, B) almost surely.
3. **The settings do not fix the hidden variable.** No function g of (a, b) gives λ almost surely.

So the quantum randomness seen at fixed settings is pure ignorance about the initial data. That missing information is carried by the hidden variable, and the experimenters' choices cannot recover it. Superdeterminism therefore cannot be the trivial conspiracy in which λ just records the settings. The hypothesis also says λ is correlated with the settings. Put together, λ is correlated with the settings but not determined by them, while the initial data determine everything.

## How it follows from the hypothesis

1. Take the violating test e. From the hypothesis, e satisfies `LocalDeterministic`, `FixedByInitialData` and `QuantumStatistics`.
2. **Outcomes from initial data** (`outcomes_init`). Locality gives A = F(a, λ) and B = G(b, λ). The initial data give (a, b) = s(init) and λ = h(init). Composing these gives Φ(z) = (F((s z).1, h z), G((s z).2, h z)). This Φ is measurable, and (A, B) = Φ(init) almost surely.
3. **Born marginals do not depend on the far setting** (`proj_add`, `bornNum_addQ/P`, `born_sumQ/P`).
   - The two spectral projections sum to the identity: proj O true + proj O false = 1.
   - `bornNum` is additive in each operator slot.
   - Hence Σ_y born(ψ, P, proj(O_B j) y) = born(ψ, P, 1), which does not depend on j. The same holds on Alice's side.
   - Through `QuantumStatistics`, the actual marginals inherit this property (`ns_A`, `ns_B`).
4. **Settings fixing the outcomes** (`obs_det`). Suppose (A, B) = Ψ(a, b) almost surely. Then every conditional probability obs(i, j, x, y) equals 1 if Ψ(i, j) = (x, y) and 0 otherwise. Dividing by the mass of each setting pair is allowed because `settings_pos` makes it nonzero. The marginals then become indicators (`margA`, `margB`).
5. Combining steps 3 and 4: Alice's value (Ψ(i, j)).1 cannot depend on j, and Bob's value (Ψ(i, j)).2 cannot depend on i. So corr(i, j) = sgn α_i · sgn β_j.
6. With α and β taking values ±1, the CHSH expression is at most 2 in absolute value. This is checked over all 16 cases. It contradicts the violation, which proves clause 2.
7. **Clause 3** (`not_lam`). If λ = g(a, b), then locality gives (A, B) = (F(a, g(a, b)), G(b, g(a, b))). That is a function of the settings, which contradicts step 6.

## Why the hypothesis is needed

The counterexample world `wC` uses the same ensemble and the same test as the frozen model `test1`, but its initial data are constant (init = 0). The outcomes of that test are not almost surely constant. For each value of A, the event with that value and settings (0, 0) has mass at least 2/80 (`wt0`, `nuJoint`). So no map of the initial data fixes the outcomes, and clause 1 fails in every test of that world.

The proof relies on the parts of the hypothesis that make it wild:
- Clause 1 needs `FixedByInitialData`.
- Clauses 2 and 3 need the quantum no-signalling marginals from `QuantumStatistics`. Without them, an outcome table that depends on both settings can reach CHSH = 4.
- All three clauses need the Bell violation.

```lean
open MeasureTheory

/-- The outcome pair is almost surely a measurable function of the given initial data. -/
def OutcomesFixedByInit {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (init : Ω → ℝ)
    (T : BellTest Ω μ) : Prop :=
  ∃ Φ : ℝ → Bool × Bool, Measurable Φ ∧ ∀ᵐ ω ∂μ, (T.A ω, T.B ω) = Φ (init ω)

/-- The outcome pair is almost surely a function of the setting pair. -/
def OutcomesFixedBySettings {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (T : BellTest Ω μ) : Prop :=
  ∃ Ψ : Fin T.mA × Fin T.mB → Bool × Bool, ∀ᵐ ω ∂μ, (T.A ω, T.B ω) = Ψ (T.a ω, T.b ω)

/-- The hidden variable is almost surely a function of the setting pair. -/
def LamFixedBySettings {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (T : BellTest Ω μ) : Prop :=
  ∃ g : Fin T.mA × Fin T.mB → ℝ, ∀ᵐ ω ∂μ, T.lam ω = g (T.a ω, T.b ω)

/-- Some Bell test has outcomes fixed by the initial data, but neither its outcomes nor its
hidden variable are fixed by the settings. -/
def Result (w : World) : Prop :=
  ∃ e : w.Exp, OutcomesFixedByInit w.init (w.test e) ∧
    ¬ OutcomesFixedBySettings (w.test e) ∧ ¬ LamFixedBySettings (w.test e)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**1. MATCH.** The three numbered clauses say what `Result` says: ∃ e, `OutcomesFixedByInit` ∧ ¬`OutcomesFixedBySettings` ∧ ¬`LamFixedBySettings`. One small gap: Ψ and g carry no measurability condition, but that does nothing on a finite set of settings. The surrounding prose goes further than the formal statement, and I would cut it:
- "Quantum randomness is pure ignorance about the initial data" and "superdeterminism therefore cannot be the trivial conspiracy" are interpretation, not theorem content.
- "λ is correlated with the settings" comes from the hypothesis, not from `Result`.

The formal claim matches, so this is YES, but only for the three numbered clauses.

**2. FROM_WILD: NO.** The one wild ingredient, ¬`SettingIndependent` (measurement dependence), is never used. The proof sketch cites only `LocalDeterministic`, `FixedByInitialData`, `QuantumStatistics` and `BellViolation`. Clause by clause:
- **Clause 1** composes two assumptions you build into the definition: A = F(a, λ), (a, λ) = (s, h)(init), so (A, B) = Φ(init). That is determinism by construction. It is bookkeeping, not a consequence of superdeterminism.
- **Clause 2** is the textbook fact that deterministic, no-signalling correlations are local (they are the 16 local vertices of the CHSH no-signalling polytope), so they satisfy |CHSH| ≤ 2. Quantum marginals are no-signalling (Σ_y proj = 1). If (A, B) were a function of (a, b), the box would be deterministic and no-signalling, so it could not violate CHSH. This is standard mathematics; superdeterminism plays no part.
- **Clause 3** follows from clause 2 by substitution: if λ = g(a, b), then outcomes = F(a, g(a, b)), G(b, g(a, b)).

So `Result` holds for any model with local-deterministic outcomes, fixed initial data, no-signalling statistics and a CHSH violation. In this formalisation those four assumptions already imply ¬`SettingIndependent` by Bell's theorem, which makes that conjunct redundant: the proof inherits only the modelling assumptions. The "Why the hypothesis is needed" section shows that `FixedByInitialData` and no-signalling are needed. It does not show that measurement dependence matters, because that part is never touched.

The physics conclusion, "λ is not just a copy of the settings", is also already understood in the measurement-dependence literature. Hall's models and the Hossenfelder–Palmer discussion take λ to be correlated with the settings, not determined by them.

**3. NOVELTY: KNOWN.**
- Searched: "deterministic no-signalling correlations are local, cannot violate CHSH". Hall gives a bound of 2 for the case with no indeterminism and no signalling. The local vertices of the CHSH no-signalling polytope are exactly the 16 deterministic boxes.
- Searched: "superdeterminism hidden variable determined by initial conditions not settings". Several papers describe the superdeterministic structure as settings plus hidden variables fixed by past or initial conditions, with measurement dependence encoded there.
- I found nothing stating this exact three-clause package. It is a straightforward repackaging of the standard result above plus definitional composition.

**Verdict:** Not worth keeping. It is a mechanised version of "deterministic + no-signalling ⇒ CHSH ≤ 2" with the superdeterminism label attached. For a version that actually depends on the wild part, the result would have to use ¬`SettingIndependent` in an essential way. One example would be a lower bound on how much λ must depend on the settings, such as Hall's mutual-information bound, derived from the size of the violation.

Sources:
- [Hall, generalised Bell inequalities: deterministic + no-signalling bound 2](https://arxiv.org/pdf/1006.3680v1)
- [Hall, local deterministic model violating CHSH via measurement dependence](https://arxiv.org/pdf/1007.5518)
- [Deterministic no-signalling ⇒ Bell inequalities given measurement independence](https://arxiv.org/pdf/1304.7409)
- [CHSH no-signalling polytope: 16 local vertices = deterministic boxes](https://arxiv.org/pdf/1812.06057)
- [Hossenfelder & Palmer, Rethinking Superdeterminism](https://arxiv.org/pdf/1912.06462v1)
- [Sen & Valentini, Superdeterministic hidden-variables models I](https://arxiv.org/pdf/2003.11989v3)
- [Analysis of superdeterministic Invariant-set theory](https://arxiv.org/pdf/2107.04761)
