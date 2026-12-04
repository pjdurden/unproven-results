# A finite universe returns exactly to its initial state within n ticks and repeats forever after

- Hypothesis: #8 Universe as a cellular automaton ([file](../../hypotheses/008-universe-as-a-cellular-automaton.md), [Lean](../../formal/H008.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [008-a-finite-universe-returns-exactly-to-its-initial-state-withi-try3.lean](008-a-finite-universe-returns-exactly-to-its-initial-state-withi-try3.lean)

## Result
Let the universe have a finite-dimensional state space ℂ^n. Under the hypothesis, there is a period p with 1 ≤ p ≤ n and a phase c (|c| = 1) such that

ψ(t + p) = c · ψ(t) for every tick t.

So within at most n Planck ticks the universe is back in exactly its initial physical state, and its whole history then repeats with that period.

Ordinary unitary quantum mechanics does not guarantee this. A finite quantum system in general only comes back approximately (quasi-periodic recurrence). An exact return can take much longer than n steps or never happen at all. For example, a qubit with U = diag(1, i) and ψ(0) = (3/5, 4/5) does not return within 2 ticks. The hypothesis removes that freedom. It forces exact recurrence, and the return time is bounded by the dimension of the Hilbert space, not by any property of the spectrum of U.

## How it follows from the hypothesis
1. **The initial state is ontological.** Apply the no-superposition clause at t = 0: ψ(0) = c₀ · b(i₀) for some index i₀ and phase |c₀| = 1.
2. **The trajectory follows the permutation (lemma `traj`).** By induction on t, ψ(t) = c_t · b(σ^t(i₀)) with |c_t| = 1. For the induction step, apply U to c_t · b(σ^t i₀). Linearity and the determinism clause give (c_t d) · b(σ(σ^t i₀)), and σ ∘ σ^t = σ^(t+1).
3. **Pigeonhole on the orbit (lemma `exists_period`).** The n + 1 points i₀, σ(i₀), …, σⁿ(i₀) lie in a set of n elements, so σ^a(i₀) = σ^b(i₀) for some a < b ≤ n. Because σ^a is injective, σ^(b−a)(i₀) = i₀. So p = b − a satisfies 1 ≤ p ≤ n.
4. **Return to the start.** By steps 2 and 3, ψ(p) = c_p · b(i₀) = (c_p c₀⁻¹) · ψ(0), and the factor c_p c₀⁻¹ has modulus 1.
5. **Periodicity everywhere (lemma `shift`).** The evolution is linear, so ψ(p) = c · ψ(0) gives ψ(t + p) = c · ψ(t) for all t, by induction using ψ(t+1) = U ψ(t).

## Why the hypothesis is needed
Without the hypothesis, the World axioms allow any unitary dynamics. Take n = 2, U = diag(1, i) and ψ(t) = (3/5, (4/5) iᵗ). This is a valid World: U is unitary, the state is normalised, and there are no pointer observables. Suppose ψ(p) = c ψ(0). The first component forces c = 1, and then the second forces iᵖ = 1. That fails for both p = 1 and p = 2, so the Result is false here (theorem `needs`).

The proof uses three parts of the hypothesis together:
- the ontological basis,
- the permutation dynamics,
- the fact that the actual state is a single ontological state.

If the actual state were a superposition of ontological states, it could mix orbits with different cycle lengths. A U that does not permute a basis has no finite orbit structure to start from.

```lean
/-- Exact recurrence within `n` ticks: there is a period `p` with `1 ≤ p ≤ n` and a global
phase `c` such that the whole history repeats, `ψ (t + p) = c • ψ t` for all `t`. -/
def Result (w : World) : Prop :=
  ∃ p : ℕ, 1 ≤ p ∧ p ≤ w.n ∧ ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ t, w.ψ (t + p) = c • w.ψ t
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English claim says the same thing as `Result`: there is a p with 1 ≤ p ≤ n and a phase c with |c| = 1 such that ψ(t+p) = c·ψ(t) for every t. Because the state only changes by a global phase, "exactly its initial physical state" (the same ray) is accurate. The commentary about ordinary QM and the diag(1, i) counterexample is extra context and doesn't add anything to the claim. I accept it.
- **Not from the wild part.** Once you strip the Hilbert-space wrapping, the hypothesis says the universe is a finite-state deterministic, reversible system: a permutation σ on n states, with the actual state always sitting on one of them. The result is then the standard pigeonhole fact that every orbit of a permutation on n points has length ≤ n. This is a special case of known mathematics, namely finite permutation orbits, or Poincaré recurrence in its trivial finite form. It is not a physical consequence of "superposition never exists." Some details point the same way:
  - The defining feature of the hypothesis, the pointer observables `A k` with definite values, plays no part in the proof.
  - The no-superposition clause is used only to put ψ(0) on a single orbit.
  - A deterministic finite automaton with no quantum language at all gives the same result, so the result tests the word "finite" (from the modelling assumptions) plus "deterministic." It does not test 't Hooft's claim that quantum states are only a statistical description.
  - The physics content is close to zero. For any realistic universe n is about exp(10^120) or more, so "recurrence within n ticks" has no observable consequence.
  - The claimed contrast with ordinary QM is also overstated. Any U that permutes a basis up to phases (a monomial unitary) already has finite order, so this is a statement about monomial unitaries, not about ontology.
- **Novelty.** 't Hooft states the result himself. His "cogwheel model" is a deterministic cycle of N ontological states, evolved by a permutation matrix, that returns exactly after N steps. He presents the generalized N-state model as the universal description of any system that is periodic with period N. A general finite permutation splits into such cogwheel cycles, each of length ≤ n, so the Result is the cogwheel periodicity he already describes.
- **Search run:** "'t Hooft cogwheel model cellular automaton finite periodic Poincaré recurrence ontological states permutation".
- **Verdict:** don't keep it. It's a correct formalization, but the result is a textbook triviality the source author already states.

Sources:
- [arXiv:1405.1548 – The Cellular Automaton Interpretation of Quantum Mechanics](https://arxiv.org/pdf/1405.1548)
- [Springer, CAI book ch. 2.1 – The Basic Structure of Deterministic Models (cogwheel / N-state periodic models)](https://link.springer.com/chapter/10.1007/978-3-319-41285-6_2)
- [arXiv:2504.06883 (Elze) – ontological states evolve by permutations, no superpositions](https://arxiv.org/html/2504.06883v1)
- [arXiv:2012.15187](https://arxiv.org/pdf/2012.15187v1)
