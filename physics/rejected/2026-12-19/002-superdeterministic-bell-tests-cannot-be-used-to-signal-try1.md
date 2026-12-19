# Superdeterministic Bell tests cannot be used to signal

- Hypothesis: #2 Superdeterminism ([file](../../hypotheses/002-superdeterminism.md), [Lean](../../formal/H002.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [002-superdeterministic-bell-tests-cannot-be-used-to-signal-try1.lean](002-superdeterministic-bell-tests-cannot-be-used-to-signal-try1.lean)

## Result

In every Bell test of a superdeterministic world, the hidden variables are correlated with the settings, and that correlation still cannot carry a message. Alice's outcome statistics P(x | i, j) = P(x, true | i, j) + P(x, false | i, j) do not depend on Bob's setting j. In the same way, Bob's outcome statistics do not depend on Alice's setting i. This is no-signalling in both directions.

This does not follow from setting dependence. A local deterministic model whose hidden variable depends on the settings can easily make Alice's outcome depend on Bob's choice. The Hypothesis rules this out because it also requires the conspiracy to reproduce quantum statistics.

## How it follows from the hypothesis

1. `proj_add`: for any matrix O, the two spectral projections add up to the identity: (1 + O)/2 + (1 − O)/2 = 1, checked entry by entry.
2. `bornNum_addR` / `bornNum_addL`: the unnormalised Born number ⟨ψ, (P ⊗ Q) ψ⟩ is additive in each slot. So summing it over Bob's two projections gives ⟨ψ, (P ⊗ 1) ψ⟩, and summing over Alice's two projections gives ⟨ψ, (1 ⊗ Q) ψ⟩.
3. `born_addR` / `born_addL`: dividing by the norm ⟨ψ, ψ⟩ carries this additivity over to the Born probabilities.
4. `main`: the Hypothesis says every test has quantum statistics. Each `obs` term in Alice's marginal becomes a Born probability. By step 3 the marginal equals `born ψ (proj (OA i) x) 1`, which does not contain Bob's setting j. The same argument applies to Bob's marginal.

## Why the hypothesis is needed

`needs` builds a world on the same 80-weight ensemble as the frozen model, with one test in which Alice's outcome copies whether Bob's setting is 0. All the structural requirements of a Bell test are met. But P(A = true | 0, 0) = 1 and P(A = true | 0, 1) = 0, so Alice can read Bob's choice from her own outcomes. Setting-dependent hidden variables alone do not stop signalling. What enforces no-signalling is the requirement that the conspiracy reproduce quantum statistics.

```lean
open MeasureTheory

section S
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Alice's marginal outcome probability `P(x | i, j)`. -/
def aliceMarg (T : BellTest Ω μ) (i : Fin T.mA) (j : Fin T.mB) (x : Bool) : ℝ :=
  obs T i j x true + obs T i j x false

/-- Bob's marginal outcome probability `P(y | i, j)`. -/
def bobMarg (T : BellTest Ω μ) (i : Fin T.mA) (j : Fin T.mB) (y : Bool) : ℝ :=
  obs T i j true y + obs T i j false y

/-- Neither side's outcome statistics depend on the other side's setting. -/
def NoSignalling (T : BellTest Ω μ) : Prop :=
  (∀ i j j' x, aliceMarg T i j x = aliceMarg T i j' x) ∧
  (∀ i i' j y, bobMarg T i j y = bobMarg T i' j y)

end S

def Result (w : World) : Prop := ∀ e : w.Exp, NoSignalling (w.test e)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The Result says that every test in the world satisfies NoSignalling in both directions, using marginals of `obs`. The English says the same thing. Two small overstatements in wording: "cannot be used to signal" means more than "the marginals don't depend on the distant setting", and "the correlation still cannot carry a message" is commentary. The formal content matches.
- **FROM_WILD ,  NO:** By the authors' own proof sketch, Result follows only from the `QuantumStatistics` conjunct. The steps are: the spectral projections sum to 1, the Born rule is linear in each slot, so each marginal is ⟨ψ,(P⊗1)ψ⟩/⟨ψ,ψ⟩. That is the standard quantum no-signalling theorem (Eberhard 1978; Ghirardi–Rimini–Weber 1980). The proof never uses the parts that are actually superdeterministic: `LocalDeterministic`, `FixedByInitialData`, `¬SettingIndependent`, and `BellViolation`. The "needs" countermodel makes the point for me. Drop quantum statistics and signalling comes back, so the hypothesis contributes nothing except the assumption that quantum mechanics holds. This is a special case of a textbook fact, recast as a statement about superdeterminism. The title also misleads: superdeterminism plays no role in why the result holds.
- **NOVELTY ,  KNOWN:**
  - Quantum no-signalling for Born-rule statistics is textbook material.
  - Sen and Valentini address this exact point for superdeterministic models. Their claim: such models reproduce marginal independence only when they are fine-tuned to quantum equilibrium. Outside equilibrium they generally violate it, through correlations in the initial conditions. That makes this Result the trivial equilibrium half of their analysis. See [Superdeterministic hidden-variables models I (arXiv:2003.11989)](https://arxiv.org/abs/2003.11989) and [II: conspiracy (arXiv:2003.12195)](https://arxiv.org/pdf/2003.12195).
  - Background on the related trade-off between determinism and signalling: [Hall, arXiv:1006.3680](https://arxiv.org/pdf/1006.3680) and [arXiv:2612.04518](https://arxiv.org/pdf/2612.04518).
- **Search run:** "superdeterminism no-signalling quantum statistics marginals independent of distant setting".
- **Verdict:** Not worth keeping. It is a known theorem about quantum statistics, and the hypothesis is decoration.

Sources:
- [arXiv:2003.11989](https://arxiv.org/abs/2003.11989)
- [arXiv:2003.12195](https://arxiv.org/pdf/2003.12195)
- [arXiv:1006.3680](https://arxiv.org/pdf/1006.3680)
- [arXiv:2612.04518](https://arxiv.org/pdf/2612.04518)
