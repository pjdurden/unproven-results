# Transition probabilities between any two Planck times are 0 or 1, and the universe exactly recurs up to a global phase

- Hypothesis: #8 Universe as a cellular automaton ([file](../../hypotheses/008-universe-as-a-cellular-automaton.md), [Lean](../../formal/H008.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [008-transition-probabilities-between-any-two-planck-times-are-0-try3.lean](008-transition-probabilities-between-any-two-planck-times-are-0-try3.lean)

## Result
For every World that satisfies the hypothesis, two things hold:

1. **No fractional transitions.** For any two ticks s and t, the overlap ⟨ψ(s)|ψ(t)⟩ has modulus exactly 0 or exactly 1. So the probability of finding the universe at time t in the state it had at time s is always 0 or 1. A survival probability can never lie strictly between 0 and 1, so smooth decay laws such as exponential decay cannot hold at the fundamental level.
2. **Exact eternal recurrence.** There is a period N ≥ 1 and a single phase c with |c| = 1 such that ψ(s + N) = c·ψ(s) for every s. The whole history repeats exactly, up to one global phase. As a result, every expectation value of every observable is periodic in time.

Generic finite-dimensional unitary evolution has neither property. Its overlaps vary continuously, and in general it only comes back approximately to earlier states (quasi-periodic), never exactly.

## How it follows from the hypothesis
1. **Overlap of two phased basis states.** Suppose ψ(s) = c_s·b_i and ψ(t) = c_t·b_j. Orthonormality then gives ⟨ψ(s)|ψ(t)⟩ = c̄_s·c_t·δ_ij (lemma `overlap_basis`).
2. **Dichotomy.** The no-superposition clause, applied at s and at t, puts both states in that form. The modulus is then |c_s||c_t| = 1 when i = j, and 0 when i ≠ j.
3. **Trajectory.** The no-superposition clause at t = 0 gives ψ(0) = c₀·b_{i₀}. Using the determinism clause and induction on t, ψ(t) = c_t·b_{σ^t(i₀)} with |c_t| = 1.
4. **Finite order.** σ belongs to the finite group Perm(Fin n), so N = orderOf σ > 0 and σ^N = 1. Therefore ψ(N) = c·b_{i₀} = (c·c₀⁻¹)·ψ(0).
5. **Shift lemma.** By induction, ψ(s + t) = U^s ψ(t) (lemma `shift`).
6. **Global recurrence.** ψ(s + N) = U^s ψ(N) = (c c₀⁻¹)·U^s ψ(0) = (c c₀⁻¹)·ψ(s). Because U is linear, the same phase works for every s, and |c c₀⁻¹| = 1.

## Why the hypothesis is needed
Take n = 2, U = diag(1, −1) (Pauli-Z) and ψ(0) = (3/5, 4/5). Then ⟨ψ(0)|ψ(1)⟩ = 9/25 − 16/25 = −7/25. Its modulus, 7/25, is neither 0 nor 1, so the Result fails (`needs`).

The no-superposition clause is what rules this out. The deterministic-permutation clause alone does not. With a monomial U and ψ(0) spread over several basis states, the overlaps can still be fractional. Without the no-superposition clause, recurrence would also hold only component by component, each with its own phase, instead of with one global phase.

```lean
/-- Transition amplitude `⟨ψ(s)|ψ(t)⟩` between the actual states of the universe at ticks `s`, `t`. -/
def overlap (w : World) (s t : ℕ) : ℂ := ∑ i, star (w.ψ s i) * w.ψ t i

/-- (1) Transition probabilities between any two times are 0 or 1 (no fractional decay);
(2) the history is exactly periodic up to one global phase. -/
def Result (w : World) : Prop :=
  (∀ s t : ℕ, ‖overlap w s t‖ = 0 ∨ ‖overlap w s t‖ = 1) ∧
  ∃ N : ℕ, 0 < N ∧ ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ s : ℕ, w.ψ (s + N) = c • w.ψ s
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**MATCH.** The headline sentence ("transition probabilities are 0 or 1, the universe recurs up to a global phase") matches the two parts of `Result`. The rest of the English claims more than the formal statement:
- "Smooth decay laws such as exponential decay cannot hold at the fundamental level." `overlap` is the overlap between states of the whole closed universe. Decay laws are about the survival amplitudes of subsystems, often with a continuum. `Result` says nothing about them.
- "Generic finite-dimensional unitary evolution has neither property" is never formalized. It is also too strong. Any `World` whose ψ(0) is an eigenvector of U has both properties with N = 1. And for a finite-dimensional unitary, exact recurrence up to a phase happens exactly when the eigenphases that ψ(0) occupies differ by rational multiples of 2π. Lean checks none of this.
- "Every expectation value of every observable is periodic" is a correct corollary, but it is not in `Result`.

So the English overclaims.

**FROM_WILD.** The "wild" content of the hypothesis is the claim that the universe is never really in a superposition. Formally, `Hypothesis` puts ψ(t) for every t in a fixed set of n phased rays from one orthonormal basis.
- Part (1) of `Result` just restates that. Two vectors from the same orthonormal basis, each times a phase, have an overlap of modulus 0 or 1. This is a one-line consequence of orthonormality.
- Part (2) is the pigeonhole/finite-order fact that a deterministic invertible map on a finite set is periodic, pushed through linearity. It is ordinary finite-group theory (orderOf σ) and has nothing specifically to do with 't Hooft.
- The finiteness doing the work comes from the modelling choice `n : ℕ`, which is finite dimension. It does not come from the CA idea. In the ℓ²(ℤ) automata 't Hooft actually wants, nothing forces recurrence.

So the Result is a near-restatement of the no-superposition clause plus finite-set bookkeeping. The physically wild part (classical ontology underlying QM, quantum-computer limits) is not used in any non-trivial way.

**NOVELTY.** 't Hooft's own book (arXiv:1405.1548) builds its basic example on this. The "cogwheel model" is a finite periodic automaton whose evolution is exactly periodic, with equally spaced energy levels 2πk/(Nδt). In the ontological basis, transitions are permutations, so amplitudes between ontological states are 0 or 1 in modulus. A 2026 paper (arXiv:2610.05083) also restates the equally spaced clock spectrum of a periodic CA. The search did not confirm the exact 2π/(NT) normalization in a single source, but the qualitative result (periodicity, 0/1 transitions between ontological states) is standard there.

**Verdict:** Not worth keeping. It is a tautological consequence of the hypothesis plus finite-dimensional bookkeeping, it is already in the source, and the English overreaches on decay laws and on "generic" unitary evolution.

Search: "'t Hooft cellular automaton cogwheel model periodic finite automaton energy spectrum 2π/NT" (standard).

Sources:
- [The Cellular Automaton Interpretation of Quantum Mechanics (arXiv:1405.1548)](https://arxiv.org/pdf/1405.1548)
- [arXiv:1405.1548v1](https://www.arxiv.org/pdf/1405.1548v1)
- [Springer chapter (CAI book)](https://link.springer.com/chapter/10.1007/978-3-319-41285-6_12)
- [arXiv:2005.06374](https://www.arxiv.org/pdf/2005.06374)
- [arXiv:2610.05083](https://arxiv.org/pdf/2610.05083)
