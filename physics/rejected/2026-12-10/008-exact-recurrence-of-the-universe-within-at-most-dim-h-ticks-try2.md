# Exact recurrence of the universe within at most dim H ticks

- Hypothesis: #8 Universe as a cellular automaton ([file](../../hypotheses/008-universe-as-a-cellular-automaton.md), [Lean](../../formal/H008.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [008-exact-recurrence-of-the-universe-within-at-most-dim-h-ticks-try2.lean](008-exact-recurrence-of-the-universe-within-at-most-dim-h-ticks-try2.lean)

## Result

Assume 't Hooft's hypothesis holds for a finite-dimensional world with Hilbert space ℂ^n. Then there is a single period p with 1 ≤ p ≤ n such that, at every time t, the state of the universe after p more ticks equals its current state up to a global phase:

ψ(t + p) = c ψ(t), with |c| = 1, for all t.

So the whole history, including every Born probability and every pointer reading, repeats exactly. The period is at most the Hilbert-space dimension. Ordinary unitary quantum mechanics only gives approximate (quasi-periodic) recurrence, and an exact return may never happen. The `needs` world is an example: a rotation by the angle whose cosine is 3/5, starting from (1, 0), does not return within 1 or 2 ticks.

## How it follows from the hypothesis

1. **Orbit lemma (`ontic_orbit`).** Suppose ψ(t) = c b_i with |c| = 1. Determinism says U b_j = e b_{σ j} with |e| = 1. By induction on k, ψ(t + k) = d b_{σ^k i} with |d| = 1, since the phases multiply. This step uses both the determinism clause and the no-superposition clause.
2. **Pigeonhole return (`perm_return`).** Take the n + 1 indices i, σ i, …, σ^n i. They lie in a set of size n, so two of them agree: σ^a i = σ^b i with a < b ≤ n. Since σ^a is injective, σ^(b−a) i = i. Set p = b − a, so 1 ≤ p ≤ n.
3. **Combine (`main`).** Let ψ(0) = c b_i. Step 1 gives ψ(t) = d₁ b_{σ^t i} and ψ(t+p) = d₂ b_{σ^(t+p) i}. Also σ^(t+p) i = σ^t(σ^p i) = σ^t i.
4. **Phase ratio (`phase_ratio`).** Both states are unit-phase multiples of the same vector, so ψ(t+p) = (d₂/d₁) ψ(t) with |d₂/d₁| = 1.

## Why the hypothesis is needed

Take n = 2, U equal to the real rotation [[3/5, −4/5], [4/5, 3/5]] (which is unitary), and ψ(0) = (1, 0). Then ψ(1) = (3/5, 4/5) and ψ(2) = (−7/25, 24/25). Neither has second component 0, so neither is a phase times ψ(0). No p in {1, 2} works, and Result fails. Here the dynamics do not permute any orthonormal basis that contains the actual state. The bounded exact recurrence comes from the claim that the true state always sits on one ontological basis vector and the automaton only permutes those vectors.

```lean
/-- Exact recurrence of the universe: there is a period `p` with `1 ≤ p ≤ n`
(`n` the Hilbert-space dimension) such that at every time the state after `p` more
ticks equals the present state up to a global phase. -/
def Result (w : World) : Prop :=
  ∃ p : ℕ, 1 ≤ p ∧ p ≤ w.n ∧
    ∀ t : ℕ, ∃ c : ℂ, ‖c‖ = 1 ∧ w.ψ (t + p) = c • w.ψ t
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English claim says what `Result` says: there is a p with 1 ≤ p ≤ n such that ψ(t+p) = c·ψ(t) with |c| = 1 for every t. "Every Born probability and pointer reading repeats" follows directly from equality up to a global phase. The line that ordinary unitary QM gives only quasi-periodic recurrence is background, not part of the claim, and the rotation by arccos(3/5) does show the bound fails without the hypothesis. One caveat: the English says ordinary QM "only" gives approximate recurrence, but plenty of unitaries with no ontological basis also recur exactly within n steps. Nothing formal depends on this, so I still count it as a match.
- **FROM_WILD.** The proof does use the wild clauses: determinism as a basis permutation, and the actual state never being a superposition. But it uses them only by restating them. Once you assume the state is always one of n basis vectors up to a phase and the dynamics permute those vectors, the conclusion is the textbook fact that a permutation of an n-element set has finite order, plus pigeonhole. Every finite, deterministic, reversible system is periodic with period at most its number of states. It is weaker still than presented. Pigeonhole on ψ(0..n), using only the no-superposition clause and invertibility of U (a modelling assumption), gives the same result without the determinism clause. The physical content is also an artefact of the finite-dimensional `World`. 't Hooft's universe is not a single n-state system with n near dim H, and a period of at most n Planck ticks says nothing testable. In short, this is a special case of "finite reversible automaton ⇒ periodic", restated in Hilbert-space language.
- **NOVELTY.** This is known, and 't Hooft discusses it himself. His "cogwheel" models are exactly this: a finite deterministic automaton breaks down into periodic cogwheels sharing one time step δt, with periods set by the number of states, and their discrete energy spectra E = 2πk/(Nδt) are a direct restatement of exact periodicity. See arXiv:1405.1548 (chapter 2, "The Basic Structure of Deterministic Models"). Search used: "'t Hooft cogwheel model cellular automaton periodic finite states period energy spectrum."
- **Verdict:** not worth keeping. It's a correct and clean formalisation, but the result is trivial for finite automata and appears explicitly in the source.

Sources:
- [The Cellular Automaton Interpretation of Quantum Mechanics (arXiv:1405.1548)](https://arxiv.org/pdf/1405.1548)
- [arXiv:1405.1548v1](https://www.arxiv.org/pdf/1405.1548v1)
- [Springer ch. 2, "The Basic Structure of Deterministic Models"](https://link.springer.com/chapter/10.1007/978-3-319-41285-6_2)
- [Springer ch. 12](https://link.springer.com/chapter/10.1007/978-3-319-41285-6_12)
- ['t Hooft, arXiv:2005.06374](https://www.arxiv.org/pdf/2005.06374)
