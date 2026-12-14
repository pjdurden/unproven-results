# The universe's quantum state returns to itself within n Planck ticks

- Hypothesis: #8 Universe as a cellular automaton ([file](../../hypotheses/008-universe-as-a-cellular-automaton.md), [Lean](../../formal/H008.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [008-the-universe-s-quantum-state-returns-to-itself-within-n-plan-try1.lean](008-the-universe-s-quantum-state-returns-to-itself-within-n-plan-try1.lean)

## Result

Let n be the dimension of the Hilbert space. There is a period T with 1 ≤ T ≤ n and a phase c with |c| = 1 such that, for every tick t,

ψ(t + T) = c · ψ(t).

The state of the whole universe repeats exactly, up to a global phase that cannot be observed. It does so after at most n elementary steps.

Ordinary unitary dynamics does not have to behave this way. A finite quantum system is in general only quasi-periodic: its state may never return exactly, and when it does return, the time can be longer than the dimension. Take n = 2, U = diag(1, i) and a superposed initial state. The state first returns after 4 ticks, not within 2.

## How it follows from the hypothesis

1. "No real superpositions" at t = 0 gives ψ(0) = c₀ · b(i₀) for some ontological state i₀ and some phase c₀.
2. Orbit lemma (`horb`). Induct on t, using determinism (U b(i) = d · b(σ i)) and linearity of U. This gives ψ(t) = c_t · b(σᵗ i₀) with |c_t| = 1, because the phases multiply and their norms stay at 1.
3. Pigeonhole (`exists_return`). The n + 1 points σ⁰ i₀, …, σⁿ i₀ lie in a set of size n, so two of them are equal: σᵃ i₀ = σ^(a+d) i₀ with 1 ≤ d ≤ n. Since σᵃ is injective, σᵈ i₀ = i₀. Set T = d.
4. Steps 1 to 3 give ψ(T) = c_T · b(i₀) = (c_T c₀⁻¹) · ψ(0). Here c₀ ≠ 0 because |c₀| = 1, and |c_T c₀⁻¹| = 1.
5. Induct on t again, using ψ(t+1) = U ψ(t) and linearity of U. This carries ψ(T) = c ψ(0) to ψ(t + T) = c ψ(t) for every t.

## Why the hypothesis is needed

Take n = 2, U = diag(1, i) (unitary), ψ(t) = (3/5, (4/5) iᵗ), and no pointer observables. This is a valid `World`. Suppose ψ(T) = c ψ(0). The first component forces c = 1, and the second then forces iᵀ = 1. That fails for T = 1 and for T = 2, so no period T ≤ 2 exists and Result fails. The bound comes from the hypothesis: ontological states evolve deterministically by a permutation.

```lean
/-- Exact recurrence (up to an unobservable global phase) within at most `n` ticks. -/
def Result (w : World) : Prop :=
  ∃ T : ℕ, 1 ≤ T ∧ T ≤ w.n ∧ ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ t, w.ψ (t + T) = c • w.ψ t
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**1. MATCH.** The English matches `Result` exactly. It says there is a T with 1 ≤ T ≤ n and a phase c with |c| = 1 such that ψ(t+T) = c·ψ(t) for every t. The headline says the state "returns to itself", but the body says this is up to a global phase. The U = diag(1, i) example is a correct check that the hypothesis is needed. It is commentary and adds nothing to the claim.

**2. FROM_WILD: NO.** The hypothesis is not decorative. The counterexample shows the modelling assumptions alone do not give the result. But the hypothesis is used in a trivial way, and the result is close to a restatement of it:
- The hypothesis says the real state is always one of n basis states, up to phase, and one step moves it by a permutation σ.
- Any orbit of a permutation of n points comes back within n steps. That is the pigeonhole principle, or just the fact that cycles of σ have length ≤ n. The phases are unobservable by construction.
- So the result is "a deterministic reversible system with finitely many states is periodic". That is textbook, and it is exactly 't Hooft's own "cogwheel model".
- Only two clauses are used: determinism and "no superposition" at t = 0. The pointer-observable clause plays no part.
- The physics adds nothing. n is the dimension of a finite Hilbert space, and for a real universe it would be something like exp(10¹²⁰). A recurrence bound of n Planck ticks is therefore vacuous and cannot be tested. It is weaker than ordinary Poincaré recurrence in finite-dimensional quantum mechanics, which already gives approximate returns.
- It says nothing about superposition, quantum computing advantage, or the Standard Model, which is what makes the hypothesis wild.

**3. NOVELTY: KNOWN.** 't Hooft's book (arXiv:1405.1548, the chapter on the cogwheel model) describes a system that permutes N ontological states as "the universal description of any system that is periodic with a period of N steps in time". Elze (arXiv:2008.01721) says that all models with finitely many states evolving by permutations can be mapped onto combinations of cogwheel models, which are periodic by construction. The recurrence bound is the cogwheel picture with the phase stated explicitly.

**Verdict:** Not worth keeping. It is a correct, Lean-checked, elementary consequence that 't Hooft already states in the source.

Search: "'t Hooft cellular automaton cogwheel model periodic finite number of states period N".

Sources:
- [The Cellular Automaton Interpretation of Quantum Mechanics (arXiv:1405.1548)](https://arxiv.org/pdf/1405.1548)
- [Springer chapter, 't Hooft CAI book](https://link.springer.com/chapter/10.1007/978-3-319-41285-6_12)
- [Elze, "Are quantum spins but small perturbations of ontological Ising spins?" (arXiv:2008.01721)](https://arxiv.org/pdf/2008.01721)
- [The Dirac Equation, Mass and Arithmetic by Permutations of Automaton States (arXiv:2504.06883)](https://arxiv.org/pdf/2504.06883)
