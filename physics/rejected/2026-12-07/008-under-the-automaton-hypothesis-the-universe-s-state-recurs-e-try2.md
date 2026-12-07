# Under the automaton hypothesis, the universe's state recurs exactly within n Planck ticks

- Hypothesis: #8 Universe as a cellular automaton ([file](../../hypotheses/008-universe-as-a-cellular-automaton.md), [Lean](../../formal/H008.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [008-under-the-automaton-hypothesis-the-universe-s-state-recurs-e-try2.lean](008-under-the-automaton-hypothesis-the-universe-s-state-recurs-e-try2.lean)

## Result

Take any world that satisfies the hypothesis, with Hilbert-space dimension n. Then there is a time p with 1 ≤ p ≤ n and a single phase d with |d| = 1 such that, at every tick t,

ψ(t + p) = d · ψ(t).

So the actual quantum state of the universe is exactly periodic up to a global phase. Its period is at most the dimension of the state space. As a result, every Born probability |⟨φ, ψ(t)⟩|², for any vector φ, repeats exactly with period p.

Ordinary unitary quantum mechanics does not give this. A finite-dimensional unitary evolution is in general only quasi-periodic. Even when it is exactly periodic, the period can be much longer than n. The counterexample below has n = 2 and a state that does not recur within 2 ticks.

## How it follows from the hypothesis

1. **Iterating the deterministic step.** Induction on k shows that U^k sends the ontological state b_i to e · b_{σ^k(i)}, for some phase e with |e| = 1 (lemma `ont_iter`).
2. **Orbit bound by pigeonhole.** Consider the n + 1 points σ^0(i₀), ..., σ^n(i₀) in a set of n states. Two of them coincide, say σ^a(i₀) = σ^c(i₀) with a < c. Since σ^a is injective, σ^(c−a)(i₀) = i₀ with 1 ≤ c − a ≤ n (lemma `exists_return`).
3. **The actual state's dynamics.** Induction gives ψ(t) = U^t ψ(0) (lemma `psi_eq`).
4. **No superposition at time 0.** The hypothesis gives ψ(0) = c₀ · b_{i₀}. By steps 1 and 2, U^p b_{i₀} = e · b_{i₀} for p = c − a.
5. **Uniform phase.** ψ(t+p) = U^t U^p (c₀ b_{i₀}) = U^t (c₀ e b_{i₀}) = e · U^t(c₀ b_{i₀}) = e · ψ(t). So d = e works for every t at once.

The proof uses the permutation dynamics σ, which is the automaton content of the hypothesis, together with the no-superposition clause.

## Why the hypothesis is needed

Take n = 2, U = diag(1, i), which is unitary, and ψ(t) = (3/5, (4/5)·iᵗ), which is normalised and evolves by U. Here U has period 4 > n.

- Suppose ψ(p) = d·ψ(0). The first component forces d = 1.
- The second component then forces iᵖ = 1.
- This fails for p = 1 and for p = 2.

So no exact recurrence happens within n ticks. In this world the state is a genuine superposition of eigenstates of a dynamics that is not a permutation.

```lean
/-- Exact recurrence: the actual state returns to itself up to one global phase after
some period `p` with `1 ≤ p ≤ n`, at every tick. -/
def Result (w : World) : Prop :=
  ∃ p : ℕ, 1 ≤ p ∧ p ≤ w.n ∧ ∃ d : ℂ, ‖d‖ = 1 ∧ ∀ t, w.ψ (t + p) = d • w.ψ t
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English headline is a little loose. It says "the state recurs exactly", but the result only gives recurrence up to a global phase d. The body text states the phase correctly. The claim that Born probabilities repeat follows directly from the result. The comparison with ordinary quantum mechanics is commentary, and the n=2 counterexample checks out: with U=diag(1,i), d must be 1 and iᵖ≠1 for p=1,2. Nothing material is overclaimed, so YES.
- **From the wild part.** The result does use the wild clauses: permutation dynamics, plus the actual state being a single ontological state at t=0. Once you assume those, though, the result is just elementary math. A permutation of n elements has every orbit of length at most n (pigeonhole), and the phase carries through linearly. "A finite, deterministic, reversible automaton is periodic with period ≤ number of states" restates the hypothesis in finite dimensions. It is not a non-trivial consequence of it.
  - The physics content is nil. The pointer-observable clause is never used. The no-superposition clause is only needed at t=0.
  - For any physically sensible n (something like exp(10^120) for the universe), the bound "recurs within n Planck ticks" is vacuous and can never be tested.
  - The finite-dimensional model builds the recurrence in. Real 't Hooft automata on infinite lattices need not recur at all.
- **Novelty.** This is standard in 't Hooft's own framework. His "cogwheel model" says finite deterministic time-reversible systems are permutations, which break up into periodic cycles of length ≤ N, with an evenly spaced spectrum 2πk/(Nδt). He also states that every finite permutation model is a combination of cogwheels, which already implies exact periodicity with period ≤ N on each cycle. It is also just Poincaré recurrence for a finite reversible map.
- **Verdict.** Not worth keeping. It is a textbook consequence that is already in the source, and the hypothesis is used only in the trivial way it was defined.

Sources:
- [The Cellular Automaton Interpretation of Quantum Mechanics (arXiv:1405.1548)](https://arxiv.org/pdf/1405.1548)
- [Springer, Ch. 2.1 The Basic Structure of Deterministic Models](https://link.springer.com/chapter/10.1007/978-3-319-41285-6_2)
- [arXiv v1](https://www.arxiv.org/pdf/1405.1548v1)
- [export.arxiv.org/abs/2001.11909](https://export.arxiv.org/pdf/2001.11909)
- [arXiv:2401.08253](https://arxiv.org/html/2401.08253v2)
