# Information loss cannot be undone by random-unitary processing of the radiation

- Hypothesis: #43 Black holes really destroy information ([file](../../hypotheses/043-black-holes-really-destroy-information.md), [Lean](../../formal/H043.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [043-information-loss-cannot-be-undone-by-random-unitary-processi-try2.lean](043-information-loss-cannot-be-undone-by-random-unitary-processi-try2.lean)

## Result
Suppose evaporation turns some pure state into a mixed one. Then no random-unitary operation on the outgoing radiation can reverse evaporation. A random-unitary operation applies the unitary `U_k` with probability `p_k`, so it acts as ρ ↦ Σ_k p_k U_k ρ U_k†. The model allows any finite number of unitaries, any unitaries and any probabilities. For each such operation R there is an infalling state ρ with R(evap ρ) ≠ ρ.

This covers every reversal built from unitary dynamics plus classical randomness, for example scrambling by an environment whose unitary is not known. So in this model, randomness in the dynamics cannot hide the lost information as an "unknown unitary" that could later be undone.

## How it follows from the hypothesis
1. A normalised pure state P = |ψ⟩⟨ψ| has purity 1, since Tr(P²) = (⟨ψ|ψ⟩)² (`purity_pure`).
2. The radiation σ = evap P is positive semidefinite, because evap preserves positivity and P = A†A is positive semidefinite (`pure_psd`). So σ is Hermitian. This is the step that uses positivity.
3. For Hermitian X and Y, 2 Re Tr(XY) ≤ Re Tr(X²) + Re Tr(Y²). This follows from Re Tr((X−Y)†(X−Y)) ≥ 0, a sum of squared moduli (`re_trace_ctm_nonneg`, `re_trace_mul_le`).
4. Each X_k = U_k σ U_k† is Hermitian and Tr(X_k²) = Tr(σ²), by U†U = 1 and cyclicity of the trace (`conj_herm`, `conj_sq_trace`). Step 3 then gives Re Tr(X_k X_l) ≤ purity(σ) for every pair k, l.
5. The purity of the mixture Σ p_k X_k expands as Σ_{k,l} p_k p_l Re Tr(X_k X_l) (`purity_mix`). With p_k ≥ 0 and Σ p_k = 1, step 4 bounds this by purity(σ).
6. If the operation recovered P, step 1 and step 5 would give 1 ≤ purity(σ). The hypothesis says purity(σ) < 1, which is a contradiction.

## Why the hypothesis is needed
Take the world of dimension 2 where evap is the identity, so no information is lost. There the trivial operation (one unitary U = I, probability 1) recovers every infalling state, so Result fails. This is `needs`.

The Result is also strictly weaker than the Hypothesis. Consider the map that sends every state to one fixed pure state. Its outputs are all pure, so the Hypothesis fails for it. It cannot be reversed by any linear map either, so it satisfies the conclusion. So the Result says more than "the hypothesis in other words".

```lean
open Matrix
open scoped ComplexOrder

/-- Random-unitary processing: apply the unitary `U k` with probability `p k`. -/
def randomUnitary {N : ℕ} (m : ℕ) (p : Fin m → ℝ) (U : Fin m → Matrix (Fin N) (Fin N) ℂ)
    (ρ : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  ∑ k, (p k : ℂ) • (U k * ρ * star (U k))

/-- No random-unitary operation on the radiation reverses evaporation. -/
def Result (w : World) : Prop :=
  ∀ (m : ℕ) (p : Fin m → ℝ) (U : Fin m → Matrix (Fin w.n) (Fin w.n) ℂ),
    (∀ k, 0 ≤ p k) → ∑ k, p k = 1 → (∀ k, star (U k) * U k = 1) →
    ∃ ρ : Matrix (Fin w.n) (Fin w.n) ℂ, randomUnitary m p U (w.evap ρ) ≠ ρ
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** In Lean, ρ ranges over every complex matrix. The English says "infalling state". These are equivalent: R∘evap is linear and density matrices span Mₙ(ℂ), so if R∘evap ≠ id anywhere, it also differs on some density matrix (and the proof uses the pure state itself). The "Why the hypothesis is needed" side remarks are also sound: ρ ↦ Tr(ρ)|φ⟩⟨φ| is linear and cannot be inverted. One small overreach: the line about "randomness cannot hide the lost information as an unknown unitary" is commentary, not something Result states. It is harmless, but it frames a near-tautology as a physical insight.
- **FROM_WILD: NO.** The only thing used from the hypothesis is "evap sends some pure state to something with purity < 1", which is just the definition of non-unitarity / information loss as written in `Hypothesis`. Everything else is a textbook fact: a mixed-unitary channel cannot increase purity. Convexity of ‖·‖₂² plus unitary invariance gives Tr(Φ(σ)²) ≤ Tr(σ²). More generally this holds for all unital channels, by majorization (Uhlmann; Nielsen–Chuang). So the Result is "purity < 1 stays < 1 under a purity-non-increasing map, so it can't come back to 1". That is a one-line corollary of the hypothesis plus known matrix inequalities. The physics content (whether Hawking evaporation really is non-unitary) carries no weight in the argument. It is close to a restatement: "information is lost" ⇒ "it can't be recovered by operations that can't create information".
- **NOVELTY: KNOWN.** The standard fact that mixed-unitary channels make outputs no purer than inputs, S(ρ) ≤ S(Φ(ρ)), is in Watrous's *Theory of Quantum Information*, ch. 4, which says mixed-unitary (and unital) channels cannot increase purity or decrease entropy. In the black-hole literature it is also standard that non-unitary $-matrix evolution cannot be undone by unitary or random-unitary post-processing; that is the whole point of Hawking's superscattering argument and of the Unruh–Wald review (arXiv:1703.02140).
- **Verdict:** not worth keeping. It is correct but trivial, and the conclusion comes from basic quantum information theory, not from the wild hypothesis.

Sources:
- [Watrous, TQI ch. 4 (mixed-unitary / unital channels)](https://cs.uwaterloo.ca/~watrous/TQI/TQI.4.pdf)
- [arXiv:quant-ph/0505048](https://www.arxiv.org/abs/quant-ph/0505048)
- [Regions of mixed unitarity for unital channels, arXiv:2512.23598](https://arxiv.org/abs/2512.23598v2)
- [Unruh & Wald, arXiv:1703.02140](https://arxiv.org/abs/1703.02140)
