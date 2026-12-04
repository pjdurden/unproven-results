# Any two moments of the universe's history are either the same state or perfectly distinguishable

- Hypothesis: #8 Universe as a cellular automaton ([file](../../hypotheses/008-universe-as-a-cellular-automaton.md), [Lean](../../formal/H008.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [008-any-two-moments-of-the-universe-s-history-are-either-the-sam-try2.lean](008-any-two-moments-of-the-universe-s-history-are-either-the-sam-try2.lean)

## Result
Take any two ticks s and t. Form the overlap amplitude between the actual states of the universe at those ticks: ⟨ψ(s), ψ(t)⟩ = Σₖ conj(ψ(s)ₖ) ψ(t)ₖ. Its modulus is always exactly 0 or exactly 1. Put another way, the quantum transition probability |⟨ψ(s), ψ(t)⟩|² between any two moments in history can only be 0 or 1.

So either the world comes back to exactly the same physical state up to a phase, or its state can be told apart from the earlier one with certainty. Two moments are never "partly the same state". Ordinary unitary quantum dynamics usually produces a continuous range of intermediate overlaps. For example, rotating by a generic angle θ gives the overlap cos θ.

## How it follows from the hypothesis
1. The hypothesis gives an orthonormal ontological basis b, with Σₖ conj(b i k) b j k = δᵢⱼ. Its no-superposition clause says that at tick s the state is ψ(s) = c·b(i) with |c| = 1, and at tick t the state is ψ(t) = d·b(j) with |d| = 1.
2. Put both expressions into the overlap and pull out the phases (`star_mul'`, `Finset.mul_sum`). This gives ⟨ψ(s), ψ(t)⟩ = conj(c)·d·Σₖ conj(b i k) b j k.
3. Orthonormality turns the sum into δᵢⱼ, so ⟨ψ(s), ψ(t)⟩ = conj(c)·d·δᵢⱼ.
4. Split on whether i = j. If i = j, the modulus is |c|·|d| = 1 by `norm_mul` and `norm_star`. If i ≠ j, the overlap is 0.

## Why the hypothesis is needed
Without the hypothesis, the `World` structure accepts any unitary U. Take n = 2 and let U be the real rotation [[3/5, −4/5], [4/5, 3/5]]. It is unitary because (3/5)² + (4/5)² = 1. Set ψ(t) = Uᵗ(1, 0) and use no pointer observables. Then ⟨ψ(0), ψ(1)⟩ = 3/5, which is neither 0 nor 1. The Lean proof `needs` builds this world and shows that the Result fails at s = 0 and t = 1.

The 0-or-1 dichotomy comes from the claim that superpositions of ontological states are never the real state, together with the orthonormality of the ontological basis. Finite-dimensional unitary evolution alone does not give it. The argument does not use the permutation σ, and it holds for every pair of times.

```lean
/-- Quantum overlap amplitude between the actual states of the universe at ticks `s` and `t`. -/
def overlap (w : World) (s t : ℕ) : ℂ := ∑ k, star (w.ψ s k) * w.ψ t k

/-- Any two moments of history are either the same state (overlap of modulus 1)
or perfectly distinguishable (overlap 0): intermediate overlaps never occur. -/
def Result (w : World) : Prop :=
  ∀ s t : ℕ, ‖overlap w s t‖ = 0 ∨ ‖overlap w s t‖ = 1
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match:** The English text says the same thing as `Result`: for every pair of ticks s and t, |⟨ψ(s),ψ(t)⟩| is 0 or 1. The rotation example and the remark about cos θ only describe the setting. They don't add anything to the claim.
- **Why FROM_WILD is NO:** `Result` restates the no-superposition clause and takes nothing from the rest of the hypothesis. Two points show this.
  - The clause implies `Result` in one step. It says every ψ(t) is a phase times a vector from one fixed orthonormal set, and the overlap of two such vectors has modulus 0 or 1 by the definition of orthonormality. The writeup itself says the proof never uses σ, determinism, or the pointer observables, so the "automaton" part of the hypothesis does no work.
  - In finite dimension the converse also holds, setting σ and the pointer observables aside. If every overlap has modulus 0 or 1, the distinct states up to phase are mutually orthogonal. There are at most n of them, so they extend to an orthonormal basis b in which ψ(t) is always a basis vector up to phase. So `Result` and clause 3 are the same statement in different words.
  - Physically, the result just says "a trajectory that only visits orthonormal basis states has overlaps of 0 or 1." It doesn't depend on Planck-scale determinism. It also says nothing new about the quantum-computing consequence, which was the interesting part of the original claim.
- **Novelty:** In 't Hooft's cellular automaton interpretation, the ontological states are orthonormal and evolve into each other by permutation. That means two ontological states are either the same or orthogonal, which is this result. This is standard in 't Hooft's papers and in the follow-up literature. The search did not find this exact "overlap is 0 or 1" wording.
- **Search:** "'t Hooft cellular automaton interpretation ontological states evolve into ontological states probabilities only 0 or 1 orthogonal"
- **Verdict:** Not worth keeping. It restates the no-superposition clause and is already part of the framework.

Sources:
- [arXiv:1405.1548 ('t Hooft, CA interpretation)](https://www.arxiv.org/pdf/1405.1548v1)
- [arXiv:2107.14191](https://arxiv.org/pdf/2107.14191.pdf)
- [arXiv:2005.06374](https://www.arxiv.org/pdf/2005.06374)
- [Frontiers in Physics 2020](https://www.frontiersin.org/articles/10.3389/fphy.2020.00253/pdf)
- [arXiv:2407.13799](https://arxiv.org/pdf/2407.13799v2)
