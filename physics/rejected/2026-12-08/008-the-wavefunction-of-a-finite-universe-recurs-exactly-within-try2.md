# The wavefunction of a finite universe recurs exactly within n Planck ticks

- Hypothesis: #8 Universe as a cellular automaton ([file](../../hypotheses/008-universe-as-a-cellular-automaton.md), [Lean](../../formal/H008.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [008-the-wavefunction-of-a-finite-universe-recurs-exactly-within-try2.lean](008-the-wavefunction-of-a-finite-universe-recurs-exactly-within-try2.lean)

## Result

Take any closed finite system with Hilbert-space dimension n that satisfies 't Hooft's ontological hypothesis. Then there is a time T with 1 ≤ T ≤ n and a phase c with |c| = 1 such that, for every tick t,

ψ(t + T) = c · ψ(t).

So the actual quantum state of the universe is exactly periodic from the first tick, up to one global phase that never changes. The period is at most the Hilbert-space dimension. There is no transient before the cycle starts: the initial state itself comes back.

Ordinary quantum mechanics predicts something different. A closed finite system with a generic unitary is only quasi-periodic: its state comes close to where it started, but in general never returns exactly. Exact return within n steps is a strong, checkable restriction on the dynamics. The "no real superposition" clause is what forces it.

## How it follows from the hypothesis

1. **Ontological trajectory.** Clause 3 says that at every tick t, ψ(t) = c_t · b(i_t), where i_t is an ontological label and |c_t| = 1. Using `choose`, we pick these labels and phases as functions of t.
2. **Pigeonhole.** The n+1 ticks 0, 1, ..., n map into only n labels. So two ticks s < t ≤ n share a label: i_s = i_t.
3. **Same ray.** ψ(s) and ψ(t) are both multiples of the same basis vector b(i_s). So ψ(t) = c · ψ(s) with c = c_t / c_s. Since c_s ≠ 0, we have |c| = 1.
4. **Evolution lemma.** By induction on k, using hψ: ψ(a + k) = U^k ψ(a).
5. **Cancel the transient using unitarity.** Step 4 gives U^s ψ(t−s) = ψ(t) = c ψ(s) = U^s (c ψ(0)). Since U^s is unitary, (U^s)† U^s = 1. Applying (U^s)† to both sides gives ψ(T) = c ψ(0), with T = t − s and 1 ≤ T ≤ n.
6. **Propagate.** For every r, ψ(r + T) = U^r ψ(T) = c · U^r ψ(0) = c · ψ(r).

The proof uses only clause 3 (the real state is never a superposition) together with unitarity. It does not use clause 1, the fact that the evolution permutes the ontological states.

## Why the hypothesis is needed

Clauses 1 and 2 alone do not give the result. Take U diagonal with phases (1, e^{iθ}), where θ/2π is irrational, and start from a superposition of the two basis states. This satisfies the permutation clause and the definite-pointer clause, yet the state never comes back exactly.

The Lean counterexample `needs` makes this concrete with n = 2, U the rotation with cos = 3/5 and sin = 4/5, and ψ(0) = (1, 0):
- for T = 1, the second component of ψ(1) is 4/5;
- for T = 2, the second component of ψ(2) is 24/25.

Since ψ(0) has second component 0, c · ψ(0) also has second component 0, so neither value can match it. No T in {1, 2} works, and the Result fails.

```lean
/-- Exact recurrence: the actual state returns to itself, up to one fixed global phase,
after some period `T` with `1 ≤ T ≤ n`, and is periodic with that period forever. -/
def Result (w : World) : Prop :=
  ∃ T : ℕ, 1 ≤ T ∧ T ≤ w.n ∧ ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ t : ℕ, w.ψ (t + T) = c • w.ψ t
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English headline and the "Result" section state what `Result` says: there is a T with 1 ≤ T ≤ n and a phase c with |c| = 1 such that ψ(t+T) = c·ψ(t) for every t. That includes no transient and a fixed phase. The extra claims (that ordinary quantum mechanics with a generic U is only quasi-periodic, and the `needs` counterexample) are commentary or a separate theorem. They do not make the statement say more than it does. The `needs` counterexample is described but not shown, so I did not check it.
- **FROM_WILD.** The result is a restatement of an elementary fact: a deterministic, invertible system with finitely many states is periodic. Clause 3 forces the state to stay in one of n fixed rays. Pigeonhole then finds a repeated ray among ticks 0..n, and unitarity removes the transient. Clause 1 gives the same thing even more directly: the state is b(i) up to a phase, so it follows the cycle of i under σ, and that cycle has length ≤ n.
  - Most of the work is done by modelling choices, not by the physics: a finite n (which 't Hooft does not assume; his realistic automata are effectively infinite) and an exactly unitary discrete step.
  - The "wild" content is used only as "the state lives in a finite set of rays". The exact-recurrence conclusion therefore reflects the toy finite model, not anything new about 't Hooft's hypothesis.
  - The claimed contrast with ordinary quantum mechanics is also weak. The hypothesis requires the actual trajectory to lie on n rays, so the conclusion is just that assumption read back as a statement about time.
- **NOVELTY.** 't Hooft's own "cogwheel" model is a permutation of N ontological states with exact period N. Its evolution operator has eigenvalues that are N-th roots of unity, which means exact recurrence up to a phase. That this happens for any finite reversible automaton is standard; it is Poincaré recurrence for finite permutations, and it is discussed in the book itself.
- **Search:** one query: "'t Hooft cogwheel model periodic cellular automaton finite states period N equally spaced energy spectrum".
- **Verdict:** not worth keeping. It is a pigeonhole fact about a finite toy model, and it is already explicit in the source.

Sources:
- [The Cellular Automaton Interpretation of Quantum Mechanics, arXiv:1405.1548](https://arxiv.org/pdf/1405.1548)
- [Springer edition, chapter 12](https://link.springer.com/chapter/10.1007/978-3-319-41285-6_12)
- [Springer edition, full PDF](https://rd.springer.com/content/pdf/10.1007/978-3-319-41285-6.pdf)
- ['t Hooft, FFP11 2010](https://webspace.science.uu.nl/~hooft101/gthpub/FFP11_2010.pdf)
- [arXiv:2610.05083](https://arxiv.org/pdf/2610.05083)
