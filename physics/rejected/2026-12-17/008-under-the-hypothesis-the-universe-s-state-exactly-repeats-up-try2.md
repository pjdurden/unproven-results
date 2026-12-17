# Under the hypothesis, the universe's state exactly repeats (up to a phase) with a period no larger than its Hilbert-space dimension

- Hypothesis: #8 Universe as a cellular automaton ([file](../../hypotheses/008-universe-as-a-cellular-automaton.md), [Lean](../../formal/H008.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [008-under-the-hypothesis-the-universe-s-state-exactly-repeats-up-try2.lean](008-under-the-hypothesis-the-universe-s-state-exactly-repeats-up-try2.lean)

## Result
For every World that satisfies the hypothesis there is a period p with 1 ≤ p ≤ n (n is the dimension of the Hilbert space) and a phase c with |c| = 1 such that ψ(t + p) = c · ψ(t) for every tick t. The whole history of the universe is therefore exactly periodic, up to a global phase, with period at most n Planck ticks.

Ordinary unitary quantum dynamics in finite dimension only guarantees approximate, quasi-periodic recurrence. If the occupied energy levels have phases that are incommensurate (their ratios are irrational), the state never returns exactly. Even when the state does recur exactly, the period can be much larger than n. The cellular-automaton hypothesis rules out both cases. Exact recurrence always happens, and it happens within n ticks.

## How it follows from the hypothesis
1. Clause 3 is used at t = 0 only: ψ(0) = c₀ · b(i₀) with |c₀| = 1.
2. Clause 1, the deterministic permutation step, is applied by induction on t. It gives ψ(t) = c_t · b(σ^t(i₀)) with |c_t| = 1. Each step multiplies the phase by the unit phase from U·b(i) = c·b(σ i), using linearity of `mulVec` and σ^(t+1) = σ ∘ σ^t.
3. Pigeonhole: the n + 1 points σ^0(i₀), ..., σ^n(i₀) all lie in Fin n, so two of them are equal, say σ^a(i₀) = σ^b(i₀) with a < b ≤ n. Since σ^a is injective, σ^(b−a)(i₀) = i₀. So p = b − a satisfies 0 < p ≤ n.
4. Combining steps 1 to 3 gives ψ(p) = c_p · b(i₀) = (c_p / c₀) · ψ(0), and the phase c_p / c₀ has modulus 1.
5. Linearity of U propagates this to all times by induction: ψ(t + 1 + p) = U·ψ(t + p) = U·(c·ψ(t)) = c·ψ(t + 1).

Clause 2 (definite pointer values) and orthonormality are not used. What makes the result true is the two wild clauses: determinism on ontological states, and the absence of real superpositions.

## Why the hypothesis is needed
Take n = 2, U = diag(1, i), and ψ(t) = (3/5, iᵗ · 4/5). U is unitary, the state is normalised and evolves by U, and there are no pointer observables. Here the state does not move on a permutation of basis states; it picks up a relative phase.

Suppose ψ(t + p) = c·ψ(t). The first component forces c = 1. The second component then forces iᵖ = 1. That fails for p = 1 and for p = 2, so no period p ≤ 2 exists and the Result fails. The true period is 4, which is larger than the dimension.

```lean
/-- Exact recurrence: the actual state of the universe repeats, up to a global phase,
with some period `p` between `1` and the Hilbert-space dimension. -/
def Result (w : World) : Prop :=
  ∃ p : ℕ, 0 < p ∧ p ≤ w.n ∧ ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ t, w.ψ (t + p) = c • w.ψ t
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English claim matches `Result`: a period p with 1 ≤ p ≤ n and a unit phase c such that ψ(t+p) = c·ψ(t) for every t. The paragraph about ordinary unitary dynamics being only quasi-periodic is commentary, not part of the claim. Its counterexample (diag(1, i) with true period 4 > n = 2) is correct. Unused clauses (pointer observables, orthonormality) are disclosed.

- **FROM_WILD.** The hypothesis is needed in a formal sense: the diag(1, i) example shows that without it there is no bound p ≤ n. Even so, what remains is an immediate consequence, close to a restatement, of the wild premise, not a substantive result.
  - Clauses 1 and 3 say the state is one of n basis rays at all times and that each step moves it to another basis ray by a fixed permutation σ. A permutation of n points has every orbit of length at most n. That is the whole proof: one pigeonhole step.
  - Clause 3 alone is almost enough. It confines ψ(t) to n rays. Pigeonhole over the n+1 ticks 0…n, together with the invertibility of U, then gives recurrence within n ticks.
  - So the result is "a deterministic automaton with finitely many states is periodic," with phases added. That is the very first property of the model being hypothesised, not something derived from it. The phase bookkeeping and the unused pointer and orthonormality clauses are decoration. Treated as a hostile referee's "trivial / special case" verdict, the answer is NO.

- **NOVELTY: KNOWN.** 't Hooft's own book (arXiv:1405.1548) is built on the "cogwheel model." An N-state deterministic cycle returns to its first state after N steps. The general finite automaton is a set of such cogwheels with different periods, all sharing one time step. The evolution operator has eigenvalues e^{2πik/N}, with level spacing 2π/(Nδt). The result here is that structure stated for the orbit of one state: its period is a cycle length, which is at most n. Exact periodicity of finite classical automata, as opposed to quasi-periodic quantum recurrence, is textbook material and is discussed explicitly in the source.

- **Verdict:** not worth keeping. It is correctly formalised but trivial and already known.

Sources:
- [’t Hooft, The Cellular Automaton Interpretation of QM, arXiv:1405.1548](https://arxiv.org/pdf/1405.1548)
- [alphaxiv abstract page for 1405.1548](https://alphaxiv.org/abs/1405.1548)
- [’t Hooft, cogwheel spectrum (inspirehep copy)](https://inspirehep.net/files/74354bcc97f7b621f0df5dec5c883cc8)
- [’t Hooft FFP11 2010](https://webspace.science.uu.nl/~hooft101/gthpub/FFP11_2010.pdf)
- [Springer book chapter](https://link.springer.com/chapter/10.1007/978-3-319-41285-6_12)
- [arXiv:2610.05083 (cogwheel ↔ harmonic oscillator)](https://arxiv.org/pdf/2610.05083)
