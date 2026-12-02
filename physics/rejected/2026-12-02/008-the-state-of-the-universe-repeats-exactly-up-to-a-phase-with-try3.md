# The state of the universe repeats exactly, up to a phase, with a period of at most dim H ticks

- Hypothesis: #8 Universe as a cellular automaton ([file](../../hypotheses/008-universe-as-a-cellular-automaton.md), [Lean](../../formal/H008.lean))
- Date: 2026-12-02
- Status: REJECTED
- Lean: [008-the-state-of-the-universe-repeats-exactly-up-to-a-phase-with-try3.lean](008-the-state-of-the-universe-repeats-exactly-up-to-a-phase-with-try3.lean)

## Result
Let the Hilbert space have dimension n. Under the cellular-automaton hypothesis there is a period p with 1 ≤ p ≤ n and a phase k (|k| = 1) such that

ψ(t + p) = k · ψ(t) for every tick t.

So the actual quantum state of the whole universe repeats exactly, up to a global phase, and the period is at most the dimension of its Hilbert space.

Ordinary quantum dynamics does not behave like this. A unitary has eigenphases e^{iθ_j}. When these are incommensurate, a superposition never returns exactly, even up to phase. In that case quantum recurrence holds only approximately, and only after times that grow roughly exponentially in n. The hypothesis replaces this with an exact return within n Planck ticks.

## How it follows from the hypothesis
1. (`psi_add`) Evolving by U for t steps gives ψ(s + t) = U^t ψ(s). This is proved by induction from `hψ`.
2. (`cancel_pow`) U^a is unitary because the unitary group is closed under powers. So U^a x = U^a y implies x = y: multiply both sides by (U^a)†.
3. (`recur_shift`) Suppose a < e and ψ(e) = k ψ(a). Write ψ(e) = U^a ψ(e − a) and ψ(a) = U^a ψ(0), then cancel U^a. This gives ψ(e − a) = k ψ(0). Because the dynamics is reversible, the past can be recovered from the future.
4. (`recur`) The no-superposition clause says ψ(t) = c_t · b_{i(t)} with |c_t| = 1, where i(t) labels one of only n ontological states. Consider the n + 1 times 0, 1, …, n. By pigeonhole (`Fintype.exists_ne_map_eq_of_card_lt`), two of them, a < e, have i(a) = i(e). Then ψ(e) = (c_e / c_a) ψ(a), and the factor c_e / c_a has norm 1. Step 3 gives a return to ψ(0) at time p = e − a, with 1 ≤ p ≤ n.
5. (`main`) Apply U^t to ψ(p) = k ψ(0) and use step 1. This gives ψ(p + t) = k ψ(t) for all t.

## Why the hypothesis is needed
Without the hypothesis, the state can be a genuine superposition whose overlaps keep changing. Here is a counterexample. Take n = 2, let U be the rotation with cos = 3/5 and sin = 4/5, and let ψ(0) = (1, 0). Then ψ(1) = (3/5, 4/5) and ψ(2) = (−7/25, 24/25). Both have a nonzero second component, so neither is a phase multiple of ψ(0). That rules out a return with period p ≤ 2. This world is unitary and normalised, and it has no pointer observables, so `Result` fails there. The hypothesis is what reduces the state space to n discrete classical configurations. Reversible deterministic dynamics on finitely many configurations must cycle, and that cycling is the source of the exact recurrence.

```lean
/-- The actual state of the universe is exactly periodic up to a global phase,
with a period `p` between `1` and the Hilbert-space dimension `n`. -/
def Result (w : World) : Prop :=
  ∃ p : ℕ, 1 ≤ p ∧ p ≤ w.n ∧ ∃ k : ℂ, ‖k‖ = 1 ∧ ∀ t : ℕ, w.ψ (p + t) = k • w.ψ t
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match:** The English statement agrees with `Result`. It says there is a period p with 1 ≤ p ≤ n and a unit-norm phase k such that ψ(p+t) = k·ψ(t) for all t. p does not have to be the minimal period, and the English never claims it is. The case n = 0 cannot occur, because `hnorm` forces n ≥ 1. The added commentary about ordinary quantum dynamics only gives context and does not change the claim.
- **From the wild part: no.** The proof does use the "no real superposition" clause, so this is not decorative use. But what that clause gives, combined with the modelling assumptions, makes the result a restatement of a textbook fact. Reversible deterministic dynamics on a finite set of n states always cycles with period ≤ n. That is just pigeonhole plus invertibility. Under the clause, ψ is confined to n rays and U is invertible, so the formalisation is close to saying "a finite reversible automaton is periodic."
- **The modelling assumption does the real work.** The finite-dimensional Hilbert space `ℂ^n`, not the physics of the hypothesis, produces the periodicity. 't Hooft's actual proposal is an automaton of unbounded or infinite size, where no such bounded recurrence follows. So the result is an artifact of the finite model, not a consequence of the cellular-automaton interpretation itself.
- **The permutation clause σ is never used.** The proof only needs unitarity of U plus the pigeonhole argument on ontological labels, which suggests the result does not depend on the specific "determinism" content.
- **Calling it "exact return within n Planck ticks" oversells it.** For a universe-sized n, the bound is a meaningless astronomical number. It contrasts with ordinary quantum recurrence only because finiteness was assumed.
- **Novelty: known.** In 't Hooft's own book (arXiv:1405.1548, ch. 2, "cogwheel models"), a finite deterministic reversible model returns to its initial state after a fixed number of steps, and the general model is a collection of periodic cogwheels. The Springer chapter "The Basic Structure of Deterministic Models" says the same. This result is that statement written in Hilbert-space language.
- **Searches:** "'t Hooft cogwheel model finite deterministic automaton periodic Poincaré recurrence cellular automaton interpretation"

Sources:
- [arXiv:1405.1548 – The Cellular Automaton Interpretation of Quantum Mechanics](https://arxiv.org/pdf/1405.1548)
- [Springer – 2.1 The Basic Structure of Deterministic Models](https://link.springer.com/chapter/10.1007/978-3-319-41285-6_2)
- [arXiv:2504.06883 (Elze)](https://arxiv.org/html/2504.06883v1)
- [arXiv:2610.05083](https://arxiv.org/pdf/2610.05083)
