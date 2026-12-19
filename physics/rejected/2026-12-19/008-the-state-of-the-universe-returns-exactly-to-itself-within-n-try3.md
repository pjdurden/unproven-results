# The state of the universe returns exactly to itself within n Planck ticks

- Hypothesis: #8 Universe as a cellular automaton ([file](../../hypotheses/008-universe-as-a-cellular-automaton.md), [Lean](../../formal/H008.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [008-the-state-of-the-universe-returns-exactly-to-itself-within-n-try3.lean](008-the-state-of-the-universe-returns-exactly-to-itself-within-n-try3.lean)

## Result

Take a closed system whose Hilbert space has dimension n. Then there is a period p with 1 ≤ p ≤ n and a phase c with |c| = 1 such that ψ(t + p) = c·ψ(t) for every tick t. So the actual state of the universe repeats exactly, up to an unobservable global phase, and it does so within n elementary time steps. Every expectation value, probability and recorded outcome is therefore exactly periodic with period at most n.

Ordinary quantum mechanics does not give this. A finite-dimensional unitary evolution is generically only quasi-periodic. If the eigenphases of U are incommensurate, a superposition never comes back to itself exactly. Even when it does, the return time can be far longer than n: in a suitable rotation the first return comes only after 4 ticks with n = 2.

## How it follows from the hypothesis

1. By clause 3 at t = 0, the initial state is ψ(0) = c₀·b(i₀) for one ontological state b(i₀), with |c₀| = 1.
2. Induction on t, using clause 1 (U b(i) = d·b(σ i) with |d| = 1) and linearity of U, gives ψ(t) = c_t·b(σᵗ i₀) with |c_t| = 1. The actual state follows the automaton's orbit and never spreads into a superposition.
3. Pigeonhole: the map k ↦ σᵏ(i₀) for k = 0, …, n sends n+1 indices into n ontological states. So σᵃ(i₀) = σᵉ(i₀) for some a < e ≤ n.
4. σᵃ is injective, so σ^(e−a)(i₀) = i₀. Set p = e − a, which gives 1 ≤ p ≤ n.
5. By step 2, ψ(p) = c_p·b(i₀) = (c_p/c₀)·ψ(0), and this phase has modulus 1.
6. Induction on t, using ψ(t+1) = Uψ(t) and linearity, extends this to ψ(t + p) = (c_p/c₀)·ψ(t) for all t.

## Why the hypothesis is needed

The ingredient that matters is that no superposition is ever real. Determinism in clause 1 alone only makes U a phase-permutation matrix. A superposition of its basis vectors still picks up relative phases that need not be roots of unity, so it need not recur. The counterexample is a qubit with U = diag(1, i) and state ψ(0) = (3/5, 4/5), a genuine superposition of U's eigenstates. Then ψ(1) = (3/5, 4i/5) and ψ(2) = (3/5, −4/5). Neither is a phase multiple of ψ(0): the first component forces the phase to be 1, and then the second component would need i = 1 or −1 = 1. So no period p ≤ 2 exists.

```lean
/-- Exact recurrence: within `n` Planck ticks the actual state of the universe returns
to itself up to a global phase, and from then on repeats with that period forever. -/
def Result (w : World) : Prop :=
  ∃ p : ℕ, 1 ≤ p ∧ p ≤ w.n ∧ ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ t, w.ψ (t + p) = c • w.ψ t
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English matches `Result`: there is a p with 1 ≤ p ≤ n and a phase c with |c| = 1 such that ψ(t+p) = c·ψ(t) for all t. The extra claim that expectation values and probabilities are periodic follows directly from that, so it adds nothing. The title leaves out "up to a phase," but the body says it. The opening sentence ("Take a closed system...") reads as if it holds unconditionally, but the next section makes clear it depends on the hypothesis. That is acceptable.
- **From the wild part: no.** The result does use clause 3 ("no real superpositions"). But once clause 3 is assumed, the result is just pigeonhole on a finite set. If the state is always a phase times one of n basis states, two of the ticks 0…n land on the same basis state. Because U is invertible, that gives a return within n ticks. In fact clause 3 plus unitarity is enough without σ. That means `Result` restates the hypothesis's own content: "the universe is a reversible deterministic automaton with n states." The fact that orbits of a permutation of n elements have period ≤ n is basic mathematics. The finite-dimensional setup, which is a modelling choice, does the real work. The pointer observables in clause 2 play no role at all. The physics payoff is also nil. For any realistic universe n is about exp(10^120), so "returns within n ticks" can never be tested, and it is no sharper than the quasi-recurrence ordinary quantum mechanics already gives. The contrast with "ordinary QM," using diag(1, i) and 3-4-5 numbers, is correct but routine.
- **Novelty: known.** 't Hooft's own framework treats finite isolated deterministic blocks as periodic orbits: the cogwheel model and the periodic chain |k⟩ → |k+1 mod N⟩ with period N. He also studies the limit cycles of random automata. The result is the generic version of this. Search: "'t Hooft cellular automaton finite deterministic periodic cogwheel Poincaré recurrence." I found no paper stating the exact bound "period ≤ n up to phase," but it is too elementary to count as new. Relevant sources: [arXiv:1405.1548](https://www.arxiv.org/pdf/1405.1548v1), [arXiv:2005.06374](https://www.arxiv.org/pdf/2005.06374), [Frontiers in Physics 2020](https://www.frontiersin.org/articles/10.3389/fphy.2020.00253/pdf), [quant-ph/0604008](https://arxiv.org/pdf/quant-ph/0604008v1), [arXiv:0908.3408](https://arxiv.org/pdf/0908.3408).
- **Verdict:** not worth keeping.
