# In the automaton model, the universe's state returns exactly, up to a phase, within n Planck ticks

- Hypothesis: #8 Universe as a cellular automaton ([file](../../hypotheses/008-universe-as-a-cellular-automaton.md), [Lean](../../formal/H008.lean))
- Date: 2026-11-29
- Status: REJECTED
- Lean: [008-in-the-automaton-model-the-universe-s-state-returns-exactly-try2.lean](008-in-the-automaton-model-the-universe-s-state-returns-exactly-try2.lean)

## Result

Take a closed universe whose state space has dimension n, and suppose 't Hooft's hypothesis holds. Then the actual quantum state of the universe is exactly periodic up to one fixed global phase. There is a period p with 1 ≤ p ≤ n and a unit complex number c such that, for every tick t,

ψ(t + p) = c · ψ(t).

Every expectation value and Born probability for any observable therefore repeats exactly, with a period no longer than the dimension of the state space.

Ordinary quantum mechanics does not give this. A finite-dimensional unitary evolution is only quasi-periodic. Recurrence is approximate, and when the eigenphases are incommensurate the state never comes back exactly. Even when it does come back, the period need not be bounded by n.

## How it follows from the hypothesis

1. **Choosing the basis state.** Clause 3 of the hypothesis says the state is never a superposition. So for every tick t there is an ontological label i(t) ∈ Fin n and a unit phase c_t with ψ(t) = c_t · b_{i(t)}. In Lean, `choose` builds these.
2. **Pigeonhole.** There are n + 1 ticks 0, 1, ..., n but only n labels. Two distinct ticks x and y with x < y ≤ n must share a label (`Fintype.exists_ne_map_eq_of_card_lt`). Set p = y − x, so 0 < p ≤ n.
3. **Same label means the state repeats up to a phase.** Since c_x ≠ 0, we get b = c_x⁻¹ ψ(x). So ψ(x + p) = (c_y c_x⁻¹) · ψ(x), and ‖c_y c_x⁻¹‖ = 1 (`collide`).
4. **Running back to tick 0.** U is unitary, so U†U = 1 and `U.mulVec` is injective (`U_cancel`). Induction downward on x turns ψ(x + p) = c ψ(x) into ψ(p) = c ψ(0) (`shift_back`).
5. **Running forward to every tick.** ψ(t + 1) = Uψ(t) and U is linear, so induction upward gives ψ(t + p) = c ψ(t) for all t (`shift_forward`).

The proof uses only clause 3 (no real superpositions) and the fact that there are just n ontological labels. The permutation dynamics and the pointer-observable clauses are not used.

## Why the hypothesis is needed

The counterexample `w2` is one qubit:
- U = diag(1, i)
- ψ(0) = (3/5, 4/5)
- no pointer observables

This world satisfies the first two clauses of the hypothesis. The standard basis is permuted trivially by U, with phases 1 and i, and there are no pointer observables to constrain. Only clause 3 fails: the actual state is a genuine superposition. Then ψ(t) = (3/5, iᵗ · 4/5). Returning up to a phase forces the phase to be 1 (first component) and iᵖ = 1 (second component). Neither p = 1 nor p = 2 works, so the Result fails with n = 2. The true period here is 4 > n. If the phase i is replaced by an irrational rotation, the state never recurs exactly at all.

So the exact, dimension-bounded recurrence comes from the "no superposition" content of the hypothesis, not from its deterministic-permutation part.

```lean
/-- Exact recurrence: for some period `p` with `1 ≤ p ≤ n` Planck ticks and one fixed
unit phase `c`, the actual state of the universe satisfies `ψ (t + p) = c • ψ t` at every
tick `t`. -/
def Result (w : World) : Prop :=
  ∃ p : ℕ, 0 < p ∧ p ≤ w.n ∧ ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ t : ℕ, w.ψ (t + p) = c • w.ψ t
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
**Match.** The English headline says the state returns exactly, up to one fixed phase, with period p where 1 ≤ p ≤ n. That is what `Result` says. The extra statements (expectation values and Born probabilities repeat; ordinary quantum mechanics is only quasi-periodic) are either direct consequences or commentary. They do not widen the claim.

**From the wild part.** The proof does use clause 3 (no superposition), and the counterexample `w2` shows that clause is needed. But once clause 3 is assumed, the result is just the textbook fact that a reversible deterministic system with finitely many states is periodic, with period at most the number of states. Clause 3 says the state is always one of n rays, so pigeonhole plus the fact that U is invertible gives the recurrence. Nothing about 't Hooft's physics enters beyond "the state is a basis vector."

Most of the work is done by the modelling assumption that the dimension n is finite. 't Hooft's actual proposal is a cellular automaton at the Planck scale covering the whole universe. For that, n is effectively infinite, or at least astronomically large (around exp(10^120) for a cosmological horizon). So the bound p ≤ n says nothing physical, and the result cannot be tested even in principle.

The contrast with ordinary quantum mechanics is also overstated. Ordinary QM is not barred from exact recurrence: any eigenstate of U, or any state whose eigenphases are commensurate, recurs exactly. The difference is only that the hypothesis forces recurrence and bounds the period. So the hypothesis is used in a necessary way, but the result restates "finite automaton ⇒ periodic." That is known mathematics, applied to a premise that already says the state is a single classical configuration.

**Novelty.** 't Hooft's own book starts from this idea. His "cogwheel" model is a system that permutes N ontological states, it has period N, and its time-step operator has eigenvalues e^{2πik/N}. A deterministic automaton with N states decomposes into cogwheel cycles, each with period at most N. His 2010 FFP11 paper states it outright: "if a system has periodicity N, the eigenvalues of U0 are e^{2πin/N}." The search I ran was: "'t Hooft cellular automaton cogwheel model finite deterministic system periodic period N energy spectrum".

**Verdict.** Not worth keeping. The result is a correct restatement of known finite-state recurrence. It contains no new physics and gives no testable consequence at realistic n.

Sources:
- [The Cellular Automaton Interpretation of Quantum Mechanics (arXiv:1405.1548)](https://arxiv.org/pdf/1405.1548)
- [arXiv:1405.1548v1](https://www.arxiv.org/pdf/1405.1548v1)
- ['t Hooft, FFP11 2010](https://webspace.science.uu.nl/~hooft101/gthpub/FFP11_2010.pdf)
- [Springer chapter on the cogwheel and harmonic rotator](https://link.springer.com/chapter/10.1007/978-3-319-41285-6_12)
- [Springer book PDF](https://rd.springer.com/content/pdf/10.1007/978-3-319-41285-6.pdf)
- [arXiv:2610.05083 (cellular automaton read as a classical clock)](https://arxiv.org/pdf/2610.05083)
- [INSPIRE file](https://inspirehep.net/files/74354bcc97f7b621f0df5dec5c883cc8)
