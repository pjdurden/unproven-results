# Under 't Hooft's hypothesis the universe's state recurs exactly, up to a phase, every n! ticks

- Hypothesis: #8 Universe as a cellular automaton ([file](../../hypotheses/008-universe-as-a-cellular-automaton.md), [Lean](../../formal/H008.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [008-under-t-hooft-s-hypothesis-the-universe-s-state-recurs-exact-try2.lean](008-under-t-hooft-s-hypothesis-the-universe-s-state-recurs-exact-try2.lean)

## Result
Take any finite-dimensional world, of Hilbert-space dimension n, that satisfies the hypothesis. For every time t, the actual state at time t + n! equals the state at time t multiplied by a phase of modulus one. So the universe's quantum state is exactly periodic up to a global phase. The period n! depends only on the dimension, not on the dynamics U or the initial state.

Ordinary finite-dimensional unitary evolution only guarantees approximate (Poincaré) recurrence. Exact recurrence fails when the state is a superposition of eigenvectors of U whose eigenphases are incommensurate. No single recurrence time works for every U.

## How it follows from the hypothesis
1. (`psi_shift`) Iterating `ψ (t+1) = U ψ t` gives `ψ (t+s) = U^s ψ t` for all t and s.
2. (`orbit`) This step is an induction on s using the determinism clause. For every ontological state b i and every s, there is a unit phase d with `U^s (b i) = d • b (σ^s i)`. At each step the phases multiply and the permutations compose.
3. (`main`) σ lies in the finite group Perm(Fin n), which has n! elements. By Lagrange's theorem, `σ^(n!) = 1`.
4. (`main`) The no-superposition clause gives `ψ t = c • b i` for some i and some unit phase c.
5. (`main`) Putting these together: `ψ (t+n!) = U^(n!) (c • b i) = c • d • b i = d • (c • b i) = d • ψ t`, with ‖d‖ = 1.

## Why the hypothesis is needed
Step 4 depends on the no-superposition clause. Determinism on the ontological basis is not enough without it.

The counterexample world has n = 2, U = diag(1, i) and ψ 0 = (3/5, 4/5):
- U permutes the standard basis up to phases, with σ = id, so the determinism clause holds.
- The real state is a superposition of the two basis states, and they advance at different phase speeds.
- After n! = 2 ticks the state is (3/5, -4/5), which is not a phase multiple of (3/5, 4/5).

So `Result` fails in this world, and that is what `needs` proves.

```lean
/-- Exact recurrence: after `n!` ticks the actual state of the universe returns to itself
up to a global unit phase, at every time `t`. -/
def Result (w : World) : Prop :=
  ∀ t : ℕ, ∃ c : ℂ, ‖c‖ = 1 ∧ w.ψ (t + Nat.factorial w.n) = c • w.ψ t
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English statement says what `Result` says: for every t, ψ(t+n!) = c·ψ(t) with ‖c‖=1. The comment that "ordinary unitary evolution only gives approximate Poincaré recurrence" is extra context, not something the theorem proves. The `needs` counterexample (U = diag(1,i), ψ₀ = (3/5,4/5)) is described accurately. Fair match.
- **From the wild part: no.** The "no superposition" and "determinism" clauses together say that, up to phase, the actual state always sits on one of n rays, and U moves those rays by a fixed permutation. So the state is a finite, reversible, deterministic system, and such systems are exactly periodic. That follows from pigeonhole, or from Lagrange (the order of σ divides n!). The theorem is the hypothesis plus a textbook group-theory fact.
  - The "wild" physics does nothing beyond collapsing the model to a permutation of n states. The pointer-observable clause (clause 2) is never used.
  - The period n! is a crude bound. The real period is the order of σ along the occupied cycle, which is at most n. With n around exp(10^120) for any physically meaningful Hilbert space, the bound has no observable content.
  - The only non-trivial thing shown is that the no-superposition clause is needed. That is just the difference between "finite permutation" and "general unitary", which is well understood.
- **Novelty: known.** 't Hooft says this himself in the same book. His cogwheel model is periodic with period N. In ch. 2 he states that in any finite deterministic model every state comes back to itself after finitely many steps, and that the general model is a combination of cogwheels with different periods. The `Result` is therefore the book's own starting observation, restated with an n! bound.
- **Verdict:** Not worth keeping. It's a near-tautological consequence of a finite reversible automaton, adds nothing physically, and is already explicit in the source.
- **Search:** one query, "'t Hooft cogwheel model cellular automaton periodic finite states deterministic recurrence".

Sources:
- [arXiv:1405.1548 – The Cellular Automaton Interpretation of QM](https://arxiv.org/pdf/1405.1548)
- [Springer ch. 2, "The Basic Structure of Deterministic Models"](https://link.springer.com/chapter/10.1007/978-3-319-41285-6_2)
- [Springer ch. 12 (cogwheel model)](https://link.springer.com/chapter/10.1007/978-3-319-41285-6_12)
- ['t Hooft, Hilbert Space in Deterministic Theories (Utrecht)](https://webspace.science.uu.nl/~hooft101/gthpub/StueckelPescGtH.pdf)
- [arXiv:2610.05083](https://arxiv.org/pdf/2610.05083)
