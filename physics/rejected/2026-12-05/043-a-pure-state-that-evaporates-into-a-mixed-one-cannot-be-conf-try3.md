# A pure state that evaporates into a mixed one cannot be confirmed by any sharp test on the radiation

- Hypothesis: #43 Black holes really destroy information ([file](../../hypotheses/043-black-holes-really-destroy-information.md), [Lean](../../formal/H043.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [043-a-pure-state-that-evaporates-into-a-mixed-one-cannot-be-conf-try3.lean](043-a-pure-state-that-evaporates-into-a-mixed-one-cannot-be-conf-try3.lean)

## Result
Suppose evaporation destroys information. Then some normalised infalling pure state ψ has the following property: for some fixed δ < 1, every test of the form "is the radiation in the pure state φ?" passes with probability at most δ. A test of this form is a rank-one projective measurement. The test probability is Re⟨φ|evap(|ψ⟩⟨ψ|)|φ⟩.

This bound is uniform over all such tests, and its value can be given explicitly: δ = (1 + Tr(ρ_out²))/2. So no single observation of the outgoing radiation can tell with certainty which pure state it is in. The bound is strictly below 1, not just below 1 for each test separately. By contrast, the infalling state passes its own test |ψ⟩⟨ψ| with probability exactly 1.

## How it follows from the hypothesis
1. `pureState ψ` equals `Aᴴ A`, where `A` is the 1×n matrix with entries `star ψ`. So it is positive semidefinite. Because `pos_pres` holds, σ = evap(|ψ⟩⟨ψ|) is also positive semidefinite, and in particular Hermitian.
2. Let P = |φ⟩⟨φ| for any φ. Then Tr(Pσ) = ⟨φ|σ|φ⟩ (`trace_pureState_mul`). If φ is normalised, ⟨φ|P|φ⟩ = (⟨φ|φ⟩)² = 1, so Tr(P²) = 1 (`pureState_mulVec_dot`, `trace_pure_sq`).
3. For any matrix X, Re Tr(Xᴴ X) = Σ|X_ji|² ≥ 0 (`trace_re_nonneg`). Take X = σ − P. Both σ and P are Hermitian, so Xᴴ X = (σ − P)². Expanding and using cyclicity of the trace gives 0 ≤ Tr σ² − 2⟨φ|σ|φ⟩ + 1. That is, every test probability p satisfies 2p − 1 ≤ purity(σ) (`key_ineq`).
4. The hypothesis supplies a ψ with purity(σ) < 1. Set δ = (1 + purity(σ))/2. Then δ < 1, and step 3 gives p ≤ δ for every normalised φ.

## Why the hypothesis is needed
In `unitaryWorld`, evap is the identity. For any normalised ψ, the test φ = ψ gives Re⟨ψ|ψ⟩⟨ψ|ψ⟩ = 1. That is larger than any δ < 1, so `Result` fails. In general, the certainty gap that `Result` asserts can only exist if some pure state evolves to a non-pure one.

```lean
open Matrix
open scoped ComplexOrder

/-- Probability `Re ⟨φ|ρ|φ⟩` that the state `ρ` passes the sharp test "is the system in `φ`?". -/
def testProb {n : ℕ} (ρ : Matrix (Fin n) (Fin n) ℂ) (φ : Fin n → ℂ) : ℝ :=
  (star φ ⬝ᵥ (ρ *ᵥ φ)).re

/-- Some infalling pure state yields radiation that no rank-one test confirms
with probability above a fixed `δ < 1`. -/
def Result (w : World) : Prop :=
  ∃ ψ : Fin w.n → ℂ, star ψ ⬝ᵥ ψ = 1 ∧ ∃ δ : ℝ, δ < 1 ∧
    ∀ φ : Fin w.n → ℂ, star φ ⬝ᵥ φ = 1 → testProb (w.evap (pureState ψ)) φ ≤ δ
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** `Result` only says that some δ < 1 exists. The English goes further. It says δ = (1 + Tr ρ_out²)/2. It says the converse holds "in general", meaning the gap exists only if some pure state becomes mixed. And it reads the result as "no single observation can tell with certainty which pure state it is in". `Result` states none of these. The explicit δ appears only inside the proof, and the converse is neither formalised nor proved. Because the English claims more than the Lean statement, the answer is NO.
- **FROM_WILD:** `Result` amounts to λ_max(σ) < 1, since sup over unit φ of ⟨φ|σ|φ⟩ = λ_max(σ). For a trace-1 positive semidefinite σ, purity < 1 holds exactly when λ_max < 1. That is basic linear algebra: Tr σ² ≥ λ_max², and on the other side λ_max ≤ (1 + Tr σ²)/2 or even λ_max ≤ √(Tr σ²). So `Result` just says "σ is mixed" in another form. The hypothesis is used only to supply that one mixed output state. Nothing about black holes, evaporation or non-unitarity contributes. The same statement holds for any CPTP channel and any mixed state. Through `pos_pres`, the modelling assumptions carry the argument, and the hypothesis is close to a restatement. Note also that the `World` structure itself mixes in a modelling issue: it allows a non-unitary positive trace-preserving map that is not even completely positive. That does not affect the verdict.
- **NOVELTY:** These are textbook facts. The maximum overlap of a density matrix with any pure state is its largest eigenvalue. The largest eigenvalue is at least Tr ρ². Purity equals 1 only for pure states. Searched "largest eigenvalue density matrix bound purity Tr rho^2 maximum fidelity with pure state". Prop. 4.13 of arXiv:1410.6820 states r₁ ≥ Σ rᵢ² = Tr ρ². The Wikipedia page on purity says Tr ρ² ≤ 1, with equality only for pure states.
- **Verdict:** Don't keep it. This is a relabelled definition of mixedness with no physics content.

Sources:
- [Multipartite Quantum States and their Marginals (arXiv:1410.6820)](https://arxiv.org/pdf/1410.6820)
- [Purity (quantum mechanics) – Wikipedia](https://wikipedia.com/wiki/Linear_entropy)
- [Ferrie & Kueng, arXiv:1503.00677](https://arxiv.org/pdf/1503.00677v1)
- [Dynamics of Loschmidt echoes and fidelity decay (arXiv:quant-ph/0607050)](https://arxiv.org/pdf/quant-ph/0607050)
