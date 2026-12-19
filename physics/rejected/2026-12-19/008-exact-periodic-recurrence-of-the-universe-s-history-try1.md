# Exact periodic recurrence of the universe's history

- Hypothesis: #8 Universe as a cellular automaton ([file](../../hypotheses/008-universe-as-a-cellular-automaton.md), [Lean](../../formal/H008.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [008-exact-periodic-recurrence-of-the-universe-s-history-try1.lean](008-exact-periodic-recurrence-of-the-universe-s-history-try1.lean)

## Result
Take any World in which the hypothesis holds. Its whole history repeats exactly, up to a global phase. There is a period p ≥ 1 and a unit complex number c such that ψ(t + p) = c · ψ(t) for every tick t ≥ 0. A global phase cannot be observed. So after p Planck ticks the universe is in exactly the same physical state as at t = 0, and the same is true starting from any later tick.

A general closed quantum system in finite dimensions does not behave this way. Its state only comes back close to where it started (quasi-periodicity). It returns exactly only when the eigenphases of U are commensurate. Under the cellular-automaton hypothesis, the trajectory the universe actually follows can never be one of the incommensurate cases.

## How it follows from the hypothesis
1. "No real superpositions" gives, for each tick t, an ontological index f(t) ∈ Fin n and a unit phase c(t) with ψ(t) = c(t) · b(f(t)). These come from `choose`.
2. Pigeonhole: f maps the infinite set ℕ into the finite set Fin n, so f(x) = f(y) for some x ≠ y. Order them so that x < y.
3. Both states are multiples of the same basis vector. So ψ(y) = d · ψ(x) with d = c(y)/c(x), and ‖d‖ = 1 because ‖c(t)‖ = 1 (lemmas `key` and `hn`).
4. Backward step (lemma `back`): U is unitary, so star U · U = 1, which makes U injective (lemma `unit_inj`). If ψ(a+1) = d·ψ(b+1), then U ψ(a) = U(d ψ(b)), so ψ(a) = d ψ(b). Applying this x times turns ψ(x + p) = d·ψ(0 + x) into ψ(p) = d·ψ(0), where p = y − x > 0.
5. Forward step (lemma `fwd`): evolution is linear, so ψ(p) = d·ψ(0) carries forward to ψ(p + t) = d·ψ(t) for every t. This is the Result (lemma `recur`, theorem `main`).

## Why the hypothesis is needed
The counterexample has n = 2, U = diag(1, e^{i}) and ψ(t) = (3/5, (4/5) e^{it}). U is unitary, ψ is normalised, and ψ evolves by U. Suppose ψ(t+p) = c ψ(t) for every t. The first component forces c = 1, and the second then forces e^{ip} = 1, so p = 2πk for some integer k. If k = 0 then p = 0, which is excluded. If k ≠ 0 then π = p/(2k) would be rational, which `irrational_pi` rules out. So this World never returns exactly and Result fails. Its state is a genuine superposition of incommensurate eigenmodes, which is exactly what the hypothesis forbids.

```lean
/-- The history of the world is exactly periodic up to a global phase:
after some positive number `p` of Planck ticks the state returns to itself
(times a unit complex number), at every time. -/
def Result (w : World) : Prop :=
  ∃ p : ℕ, 0 < p ∧ ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ t, w.ψ (t + p) = c • w.ψ t
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English headline says: for any World satisfying the hypothesis, there exist p ≥ 1 and a unit c with ψ(t+p) = c·ψ(t) for all t. That is exactly what `Result` says. The surrounding text about generic quasi-periodicity and the irrational-π counterexample is offered as motivation, not as part of the claim. "Same physical state up to global phase" is a faithful reading.
- **From_wild: NO.**
  - **Only clause 3 is used.** The proof needs only the "no real superpositions" clause, plus finite n, plus U being injective (a modelling assumption). Determinism (σ), orthonormality and the pointer-observable clause are never used, so 't Hooft's actual content (permutation dynamics on an ontological basis) is decorative.
  - **Clause 3 is just a finite state space.** It says the trajectory stays inside a set of n rays, which is finitely many states. From there the result is textbook: a finite set of states plus injective dynamics means pigeonhole gives an exactly periodic orbit, with period ≤ n. That is standard mathematics applied to a restated hypothesis, not a consequence of the physics.
  - **The "wild" consequence comes from the toy model.** The striking part (exact recurrence of the universe) comes from the finite-dimensional assumption (n < ∞), not from the cellular-automaton idea. 't Hooft's real proposal allows infinite or effectively unbounded automata, where nothing forces recurrence. And under the hypothesis with finite n, U permutes a basis, so its eigenphases are automatically roots of unity. That is the "commensurate" case by construction, which is again close to a restatement.
- **Novelty: KNOWN.** 't Hooft's book treats finite automata as periodic from the start. The "cogwheel model" permutes N ontological states, and its U₀ has eigenvalues e^{2πin/N}: periodic dynamics with equally spaced energy levels. Exact recurrence of finite reversible deterministic systems is folklore (the discrete Poincaré recurrence argument). A 2026 preprint also notes that the automaton formalism has equally spaced spectra and periodic boundary conditions built in.
- **Search:** "'t Hooft cellular automaton interpretation cogwheel model finite deterministic periodic energy spectrum equally spaced".
- **Verdict:** Not worth keeping. It is a correct but trivial restatement of finite-state recurrence, and it does not reach the physics of the hypothesis.

Sources:
- [arXiv:1405.1548 – The Cellular Automaton Interpretation of QM](https://arxiv.org/pdf/1405.1548)
- [Springer book chapter (CAI of QM)](https://link.springer.com/chapter/10.1007/978-3-319-41285-6_12)
- [arXiv:2610.05083 – quantum-classical bipartite universe](https://arxiv.org/pdf/2610.05083)
- ['t Hooft FFP11 2010](https://webspace.science.uu.nl/~hooft101/gthpub/FFP11_2010.pdf)
