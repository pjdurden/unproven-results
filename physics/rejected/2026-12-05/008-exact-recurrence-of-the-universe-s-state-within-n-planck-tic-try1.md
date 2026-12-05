# Exact recurrence of the universe's state within n Planck ticks

- Hypothesis: #8 Universe as a cellular automaton ([file](../../hypotheses/008-universe-as-a-cellular-automaton.md), [Lean](../../formal/H008.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [008-exact-recurrence-of-the-universe-s-state-within-n-planck-tic-try1.lean](008-exact-recurrence-of-the-universe-s-state-within-n-planck-tic-try1.lean)

## Result

Take any finite-dimensional world of dimension `n` that satisfies the cellular-automaton hypothesis. Then there is a period `p` with `1 ≤ p ≤ n` and a single phase `c` with `‖c‖ = 1` such that `ψ(t + p) = c · ψ(t)` for every tick `t`.

So the actual state of the universe comes back exactly, up to a global phase, within at most `n` elementary ticks. After that it keeps repeating forever. Every observable statistic is therefore exactly periodic. This includes all expectation values and all outcome probabilities, for any observable and not only the pointer observables. The period is at most the dimension of the Hilbert space.

In ordinary unitary quantum mechanics in finite dimension, evolution is generally only quasi-periodic. The state comes back close to where it started but not exactly, and the usual Poincaré recurrence times grow enormously with `n`. The hypothesis forces exact recurrence within a time that grows only linearly in `n`.

## How it follows from the hypothesis

1. Unpack the hypothesis. It gives the ontological basis `b`, the permutation `σ`, and the step property `U b_i = (phase) · b_{σ i}`. Applying the "no real superposition" clause at `t = 0` gives `ψ 0 = c₀ · b_{i₀}` with `‖c₀‖ = 1`.
2. Tracking lemma (`track`), by induction on `t`: `ψ t = d_t · b_{σ^t i₀}` with `‖d_t‖ = 1`. The step from `t` to `t + 1` uses three facts:
   - `ψ(t+1) = U ψ t` and `U` is linear.
   - The deterministic step sends `b_{σ^t i₀}` to a phase times `b_{σ^{t+1} i₀}`.
   - A product of unit phases is a unit phase.
3. Orbit return lemma (`perm_return`), by pigeonhole. The map `Fin (n+1) → Fin n` given by `k ↦ σ^k i₀` has two indices `x < y` with the same image. Since `σ^x` is injective, `σ^(y−x) i₀ = i₀` (lemma `perm_aux`). This gives `p = y − x` with `0 < p ≤ n`.
4. Steps 2 and 3 together give `ψ p = d · b_{i₀}`. Since `‖c₀‖ = 1`, `c₀ ≠ 0`, so `ψ p = (d c₀⁻¹) · ψ 0`. The phase `c = d c₀⁻¹` has norm 1.
5. Induction on `t`, using `ψ(t+1) = U ψ t` and linearity of `U`, extends this to `ψ(t + p) = c · ψ t` for every `t`.

## Why the hypothesis is needed

The counterexample is a world called `rotWorld`:
- `n = 2`.
- `U` is the real rotation with cosine `3/5` and sine `4/5`. It is unitary, and its rotation angle is not a rational multiple of π.
- The starting state is `ψ 0 = (1, 0)`, and there are no pointer observables.

The second component of `ψ 1` is `4/5`, and the second component of `ψ 2` is `24/25`. The second component of `ψ 0` is 0, so neither `ψ 1` nor `ψ 2` is a multiple of `ψ 0`. Since `p` would have to be 1 or 2, the Result fails. This is a valid World, so nothing in the definition of World forces recurrence. The hypothesis is what forces it: the real state sits on a single ontological state, and a permutation moves that state around a finite orbit.

```lean
/-- The physical state recurs exactly (up to a global phase) after some period `p`
with `1 ≤ p ≤ n`, and then repeats forever. -/
def Result (w : World) : Prop :=
  ∃ p : ℕ, 0 < p ∧ p ≤ w.n ∧ ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ t, w.ψ (t + p) = c • w.ψ t
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**On MATCH.** The core sentence matches `Result`: some p with 1 ≤ p ≤ n and a unit phase c such that ψ(t+p) = c·ψ(t) for every t. The English goes beyond the formal statement in three ways, so the answer is NO.
- **Unformalised corollary.** It says every observable statistic, for any observable, is exactly periodic. This does follow, but it is not what `Result` says.
- **Misleading comparison.** It says the hypothesis forces recurrence within a time that grows only linearly in n, while Poincaré recurrence grows enormously. The comparison is unfair because n is the Hilbert-space dimension. For a physical automaton, n is exponential in the number of cells, roughly exp(10^120) for the universe. A bound of n ticks is therefore already astronomical, about the same size as the number of classical configurations. It is not a short time scale. The "linear in n" framing hides this.
- **Unproven contrast.** The claim that ordinary unitary QM is "generally only quasi-periodic" is stated as a contrast, but nothing was proved about it beyond one example, `rotWorld`.

**On FROM_WILD.** The hypothesis is used, and `rotWorld` shows it is needed. But the result follows from finiteness plus determinism, which is elementary mathematics.
- **The proof is basic finite dynamics.** Once you assume (a) the true state is always one basis vector up to phase, and (b) U is a permutation matrix with phases, the theorem is "every orbit of a permutation of n points has length at most n." Equivalently, a deterministic system with n states recurs within n steps.
- **Finiteness is a modelling choice.** The finite n is a modelling assumption, not part of 't Hooft's wild claim. Take it away (allow an infinite or unbounded state space, as 't Hooft needs for realistic physics) and the result disappears.
- **It is almost a restatement.** "The real state is always a basis state and moves by a permutation" says the state follows a permutation orbit. Concluding that it is periodic is close to a restatement or special case, not a consequence that depends on the physics.
- **The hard part is untouched.** The physically wild content is that superposition is never real and the Standard Model emerges from an automaton. The result says nothing new about either.

**On NOVELTY.** 't Hooft's own book opens with this point. Section 2 introduces the "cogwheel model": a deterministic automaton with N states is exactly periodic. Its quantum Hamiltonian has the spectrum 2πk/(NΔt) + δE for k = 0, …, N−1, and the period is at most N steps. He discusses why exact periodicity in finite systems forces large or infinite N, and he uses the N → ∞ limit to recover the harmonic oscillator. Exact recurrence of finite deterministic or permutation systems, and of unitaries that are permutation matrices with phases, is textbook material. Search used: "'t Hooft cogwheel model deterministic finite automaton periodic period N states".

**Verdict:** discard. The theorem is correct but trivial, and the headline comparison is misleading because of how big n is.

Sources:
- [arXiv:1405.1548 ('t Hooft, CA Interpretation of QM)](https://www.arxiv.org/pdf/1405.1548v1)
- [Springer book, Ch. 2: Basic Structure of Deterministic Models (cogwheel model)](https://link.springer.com/chapter/10.1007/978-3-319-41285-6_2)
- [Springer book, Ch. 12](https://link.springer.com/chapter/10.1007/978-3-319-41285-6_12)
- [Springer book, Ch. 13](https://link.springer.com/chapter/10.1007/978-3-319-41285-6_13)
- [Springer book, full PDF](https://rd.springer.com/content/pdf/10.1007/978-3-319-41285-6.pdf)
