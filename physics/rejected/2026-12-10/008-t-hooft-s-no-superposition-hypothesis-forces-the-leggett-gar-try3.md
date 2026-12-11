# 't Hooft's no-superposition hypothesis forces the Leggett–Garg inequality on every two-valued pointer observable

- Hypothesis: #8 Universe as a cellular automaton ([file](../../hypotheses/008-universe-as-a-cellular-automaton.md), [Lean](../../formal/H008.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [008-t-hooft-s-no-superposition-hypothesis-forces-the-leggett-gar-try3.lean](008-t-hooft-s-no-superposition-hypothesis-forces-the-leggett-gar-try3.lean)

## Result
If the hypothesis holds, the Leggett–Garg inequality holds for every pointer observable with values ±1 (A² = 1), at any three ticks t₁, t₂, t₃. It also holds when the three readings come from three different pointer observables. For such observables P₁, P₂, P₃, define the two-time correlator

C(P,s; Q,t) = Re ⟨ψ(0)| P_H(s) Q_H(t) |ψ(0)⟩, where P_H(s) = (Uˢ)† P Uˢ is the Heisenberg-picture observable.

Then

C(P₁,t₁; P₂,t₂) + C(P₂,t₂; P₃,t₃) − C(P₁,t₁; P₃,t₃) ≤ 1.

This inequality is the standard test of macrorealism. Ordinary quantum mechanics breaks it. In a qubit world whose pointers are σ_z, (3σ_x+4σ_z)/5 and (24σ_x+7σ_z)/25, the left side is 4/5 + 4/5 − 7/25 = 33/25 > 1. The hypothesis is said to be currently untestable, yet it implies a testable inequality on recorded quantities. Any measured Leggett–Garg violation by a two-valued quantity therefore rules that quantity out as a 't Hooft pointer variable.

## How it follows from the hypothesis
1. `psi_eq`: by induction on the evolution law, ψ(t) = Uᵗ ψ(0).
2. `pow_unitary`: Uᵗ is unitary, so (Uᵗ)† Uᵗ = 1.
3. `psi0_dot`: ⟨ψ(0)|ψ(0)⟩ = 1, from the normalisation.
4. `heis_act`, the step that uses the wild claim. The no-superposition clause says that at tick t the real state is ψ(t) = c·bᵢ with |c| = 1. By the definiteness clause, bᵢ is an eigenvector of the pointer A, so A ψ(t) = μ ψ(t). Orthonormality gives bᵢ ≠ 0, hence ψ(t) ≠ 0. Then A² = 1 forces μ² = 1, so μ = ±1. Using steps 1 and 2, A_H(t) ψ(0) = (Uᵗ)† A ψ(t) = μ (Uᵗ)† Uᵗ ψ(0) = μ ψ(0). So ψ(0) is a simultaneous ±1 eigenvector of every Heisenberg-picture pointer at every time.
5. `main`: from step 4 and step 3, each correlator equals Re(εᵢ εⱼ) with εᵢ ∈ {±1}. The eight sign patterns give ε₁ε₂ + ε₂ε₃ − ε₁ε₃ ∈ {1, −3}, which is ≤ 1.

The determinism clause (the permutation σ) is not needed. The inequality comes from the claim that the real state is never a superposition, together with definite pointer values.

## Why the hypothesis is needed
Take the qubit world `wLG`: U = 1, ψ = (1, 0), and the three Hermitian pointers with square 1 listed above. The relevant correlators are (A_a A_b)₀₀, equal to 4/5, 4/5 and 7/25, so the left side is 33/25 > 1 (`needs`). This world is a valid `World`, but its state is a superposition of the eigenstates of the second and third pointers, so the hypothesis fails.

```lean
/-- Heisenberg-picture pointer observable `k` at tick `t`: `(U^t)† A_k U^t`. -/
def heis (w : World) (k : Fin w.m) (t : ℕ) : Matrix (Fin w.n) (Fin w.n) ℂ :=
  star (w.U ^ t) * w.A k * w.U ^ t

/-- Two-time correlator `Re ⟨ψ(0)| A_k(s) A_l(t) |ψ(0)⟩` of pointer readings. -/
def corr (w : World) (k : Fin w.m) (s : ℕ) (l : Fin w.m) (t : ℕ) : ℝ :=
  (dotProduct (star (w.ψ 0)) ((heis w k s * heis w l t).mulVec (w.ψ 0))).re

/-- Leggett–Garg inequality for all two-valued (`A² = 1`) pointer observables,
at all times. -/
def Result (w : World) : Prop :=
  ∀ (k₁ k₂ k₃ : Fin w.m) (t₁ t₂ t₃ : ℕ),
    w.A k₁ * w.A k₁ = 1 → w.A k₂ * w.A k₂ = 1 → w.A k₃ * w.A k₃ = 1 →
    corr w k₁ t₁ k₂ t₂ + corr w k₂ t₂ k₃ t₃ - corr w k₁ t₁ k₃ t₃ ≤ 1
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: Verdict: not worth keeping. The theorem is Leggett and Garg's 1985 argument (definite values imply the inequality), restated in Hilbert-space notation. The English write-up also draws a physical conclusion that `Result` does not support.

**1. MATCH: NO.** The core sentence is formalized faithfully: for every Hermitian pointer with A² = 1, the three Heisenberg correlators satisfy C₁₂ + C₂₃ − C₁₃ ≤ 1 at any ticks, and the qubit counterexample (33/25) is correct arithmetic. But the write-up then says the result is "a testable inequality on recorded quantities" and that "any measured Leggett–Garg violation … rules that quantity out as a 't Hooft pointer variable." `Result` says nothing like that. `corr` is Re⟨ψ(0)|A_H(s)B_H(t)|ψ(0)⟩ evaluated on the single actual ontic state. A measured Leggett–Garg value is a statistic over many runs, and the measurements may disturb the system. In 't Hooft's own framework, lab statistics are computed with "template" superposition states, not the ontic ψ. Nothing in the formal model links `corr` to experimental data, so the "testable" claim is extra and unsupported.

**2. FROM_WILD: NO.** The no-superposition clause is technically needed (`notAlways` and `wLG` fail without it), but the way it is used makes the result a special case of a known theorem:
- The hypothesis says directly that ψ(t) = c·bᵢ, where bᵢ is an eigenvector of every pointer. So ψ(t) is a ±1 eigenvector of every two-valued pointer at every tick. That is macrorealism with definite values, plus a measurement that disturbs nothing, written into the axiom.
- Every correlator then reduces to a product εᵢεⱼ, and ε₁ε₂ + ε₂ε₃ − ε₁ε₃ ≤ 1 for ±1 values is exactly Leggett and Garg's original derivation.
- The determinism clause σ, which is the actual automaton content of 't Hooft's idea, is not used at all. That is admitted in the write-up.
- It is also a strawman of 't Hooft. Leggett–Garg violations are normally blamed on the "non-invasive measurability" assumption, not on realism. Yearsley (arXiv:1310.2149) gives an explicitly realist model in which measurements disturb the system and the quantum violations are reproduced. A deterministic automaton is realist but need not be non-invasive. The formalization only gets the inequality by declaring that every pointer is a beable *and* that the quantum vector is the ontic state, so the conclusion is built into the assumptions.

**3. NOVELTY: KNOWN.** Macrorealism plus non-invasive measurability implies the Leggett–Garg inequality; this is the textbook result (Leggett & Garg 1985). It is also well known that deterministic realist models avoid this only through invasiveness. I found nothing that applies Leggett–Garg to 't Hooft's model specifically, but this result adds nothing beyond the standard theorem.

Searches run: "'t Hooft cellular automaton interpretation Leggett-Garg inequality macrorealism" (no direct link found; 't Hooft discusses Bell, not Leggett–Garg), and "Leggett-Garg inequality superdeterminism ontological states hidden variable deterministic model violation".

Sources:
- [arXiv:1405.1548 – 't Hooft, The Cellular Automaton Interpretation of QM](https://arxiv.org/abs/1405.1548)
- [Yearsley, The Leggett-Garg Inequalities and Non-Invasive Measurability (arXiv:1310.2149)](https://arxiv.org/pdf/1310.2149)
- [Leggett–Garg inequality – Wikipedia](https://en.wikipedia.com/wiki/Leggett-Garg_inequality)
- [Frontiers in Physics 2018 ('t Hooft CA / Bell discussion)](https://frontiersin.org/articles/10.3389/fphy.2018.00081/pdf)
