# Exact recurrence of the universe within n! Planck ticks

- Hypothesis: #8 Universe as a cellular automaton ([file](../../hypotheses/008-universe-as-a-cellular-automaton.md), [Lean](../../formal/H008.lean))
- Date: 2026-12-02
- Status: REJECTED
- Lean: [008-exact-recurrence-of-the-universe-within-n-planck-ticks-try1.lean](008-exact-recurrence-of-the-universe-within-n-planck-ticks-try1.lean)

## Result

Take any finite-dimensional world of dimension n that satisfies the cellular-automaton hypothesis. Its actual state returns exactly to itself, up to an unobservable global phase, after n! elementary time steps. This holds starting from every moment:

for every tick t there is a phase c with |c| = 1 such that ψ(t + n!) = c · ψ(t).

The recurrence time n! does not depend on the dynamics U, on the initial state, or on the observables. It depends only on the dimension. Ordinary unitary quantum dynamics in finite dimension is generally only quasi-periodic. If U has eigenphases that are incommensurate, the state comes back close to where it started but never exactly. Under the hypothesis, exact and uniformly bounded recurrence is forced.

## How it follows from the hypothesis

1. Use clause 3 at time 0 only. It gives ψ(0) = c₀ · b(i₀) with |c₀| = 1.
2. Orbit lemma (`orbit`). By induction on t, ψ(t) = d · b(σᵗ(i₀)) for some phase d. In the inductive step, ψ(t+1) = U ψ(t) = d · U b(σᵗ i₀) = d·c · b(σ(σᵗ i₀)). The deterministic step supplies the phase c, and |d·c| = 1.
3. σ lies in the finite group Perm(Fin n), whose order is n!. By Lagrange (`pow_card_eq_one`), σ^(n!) = 1. So ψ(n!) = d · b(i₀).
4. Since c₀ ≠ 0, b(i₀) = c₀⁻¹ · ψ(0). That gives ψ(n!) = (d c₀⁻¹) · ψ(0), and |d c₀⁻¹| = 1.
5. Shift lemma (`shift`). By induction on t, using linearity of U, ψ(t + N) = e · ψ(t) follows from ψ(N) = e · ψ(0).

## Why the hypothesis is needed

Consider the world with n = 2 and the real rotation U = [[3/5, −4/5], [4/5, 3/5]], which is unitary. Start from ψ(0) = (1, 0) and use no pointer observables. Then ψ(2) = U²ψ(0) = (−7/25, 24/25). The second component is nonzero, so ψ(2) is not a phase times ψ(0), and recurrence fails at time 2! = 2. The rotation angle arccos(3/5) is not a rational multiple of π, so this world never recurs exactly. The real state here keeps passing through superpositions, and that is exactly what the hypothesis forbids.

```lean
/-- The universe exactly recurs (up to a global phase) after `n!` ticks, from every time. -/
def Result (w : World) : Prop :=
  ∀ t : ℕ, ∃ c : ℂ, ‖c‖ = 1 ∧ w.ψ (t + Nat.factorial w.n) = c • w.ψ t
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English statement "for every t there is a unit-modulus c with ψ(t+n!) = c·ψ(t)" says exactly what `Result` says. The extra commentary (the bound doesn't depend on U, and generic unitaries are only quasi-periodic) is accurate background and doesn't strengthen the claim. One small overreach: the rotation example says the world "never recurs exactly", but `Result` only fails at t = 2, and the never-recurs claim isn't checked. That is outside `Result`, so I still mark the match as YES.
- **From the wild part: no.** The result follows from two things only:
  - clause 1, which says U is a phase times a permutation of a basis;
  - clause 3 used once, at t = 0.

  Clause 2 (pointer observables) is never used. Clause 3 at later times is never used, because the orbit lemma derives it. What remains is the textbook fact that a deterministic, invertible map on a finite set of n states is periodic, with period dividing |Perm(n)| = n!. The bound n! comes from the finite-dimensional modelling assumption, not from "superposition never exists". The proof doesn't need superpositions to be absent at all times. It only needs the starting state to be one basis state. Then U, acting as a phase times a permutation, keeps it as one basis state up to phase. So this restates "finite deterministic systems are periodic", dressed up in Hilbert-space language. The bound is also weak: the cycle structure of σ gives the Landau-function bound g(n), which is much smaller than n!.
- **Physically, the result proves nothing about the hypothesis.** 't Hooft's ontological state space is not small and finite in any testable sense. A recurrence time of n! for the universe's Hilbert dimension n is far beyond anything observable, so this gives no prediction.
- **Novelty.** 't Hooft's own book (arXiv:1405.1548) builds finite deterministic, time-reversible models out of "cogwheels", meaning permutation cycles, which are exactly periodic. Elze's work (arXiv:2001.11909) notes that some power of a permutation matrix is a diagonal matrix of phases, which is this result. Search used: "'t Hooft cellular automaton cogwheel model periodic finite states recurrence permutation". The results only showed 't Hooft's table of contents. It lists sections on the cogwheel model and on the most general deterministic, time-reversible, finite model, but I couldn't read the content.
- **Verdict: don't keep it.** The result is correct but trivial.

Sources:
- [’t Hooft, The Cellular Automaton Interpretation of QM (arXiv:1405.1548)](https://www.arxiv.org/pdf/1405.1548v1)
- [Elze, arXiv:2001.11909](https://export.arxiv.org/pdf/2001.11909)
- [arXiv:2504.06883](https://arxiv.org/html/2504.06883v1)
- [arXiv:2610.05083](https://arxiv.org/pdf/2610.05083)
