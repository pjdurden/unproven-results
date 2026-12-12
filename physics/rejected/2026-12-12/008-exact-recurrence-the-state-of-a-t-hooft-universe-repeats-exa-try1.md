# Exact recurrence: the state of a 't Hooft universe repeats exactly, up to a phase

- Hypothesis: #8 Universe as a cellular automaton ([file](../../hypotheses/008-universe-as-a-cellular-automaton.md), [Lean](../../formal/H008.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [008-exact-recurrence-the-state-of-a-t-hooft-universe-repeats-exa-try1.lean](008-exact-recurrence-the-state-of-a-t-hooft-universe-repeats-exa-try1.lean)

## Result
In every World that satisfies the hypothesis, the actual quantum state is exactly periodic up to a global phase. There is a period `p ≥ 1` and a phase `c` with `|c| = 1` such that for every tick `t`, `ψ(t+p) = c · ψ(t)`.

Ordinary finite-dimensional unitary dynamics does not give this. In general it is only almost periodic: the state comes back arbitrarily close to where it started but never exactly. That happens whenever the eigenphases of `U` are incommensurate. So the deterministic-automaton picture predicts something standard quantum mechanics does not: exact Poincaré recurrence of the whole universe, with a period equal to the order of the automaton's permutation.

## How it follows from the hypothesis
1. (`psi_iter`) Applying the evolution law step by step gives `ψ(t+p) = U^p ψ(t)` for all `t` and `p`.
2. (`U_pow_basis`) By induction on `p`, using the determinism clause: `U^p` sends each ontological state `b i` to `c · b(σ^p i)` for some phase `c` with `|c| = 1`. The phases multiply, and their norms multiply to 1.
3. `σ` is a permutation of a finite set, so it has finite order `p = orderOf σ ≥ 1`, and `σ^p = 1`. So `U^p b i = c · b i` with `|c| = 1`.
4. The no-superposition clause at `t = 0` gives `ψ(0) = c₀ · b i`. Then `ψ(p) = U^p (c₀ b i) = c₀ c b i = c ψ(0)`.
5. Induction on `t`: `ψ(t+1+p) = U ψ(t+p) = U(c ψ(t)) = c U ψ(t) = c ψ(t+1)`. The phase `c` is the same at every time.

## Why the hypothesis is needed
Take the qubit with `U = diag(1, z)`, where `z = (3+4i)/5` lies on the unit circle, and the actual state `ψ(t) = (3/5, (4/5) zᵗ)`. Suppose `ψ(t+p) = c ψ(t)`. The first component forces `c = 1`, and then the second forces `zᵖ = 1`. But `z` is not a root of unity. Write `(3+4i)^(p+1) = (5a+3) + (5b+4)i` with integers `a, b`; this form is preserved by multiplying by `3+4i`. Then `(3+4i)^(p+1) = 5^(p+1)` would give `5a + 3 = 5^(p+1)`, which is impossible mod 5. So this World has no exact recurrence, and Result fails.

```lean
def Result (w : World) : Prop :=
  ∃ p : ℕ, 0 < p ∧ ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ t, w.ψ (t + p) = c • w.ψ t
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The "## Result" paragraph matches the Lean `Result`: there is a period p ≥ 1 and a phase c with |c| = 1 such that ψ(t+p) = c·ψ(t) for every t. The surrounding English claims more than that, though:
  - It says the period equals the order of the permutation σ. `Result` only says some p exists. The proof sketch happens to use p = orderOf σ, but the theorem doesn't state it.
  - It says this is "something standard quantum mechanics does not" predict. `Result` says nothing about ordinary QM. Many ordinary finite-dimensional worlds also satisfy it, for example any world where ψ(0) is an eigenvector of U (p = 1), or any world where U has commensurate eigenphases. The qubit counterexample only shows that `Result` can fail. It does not show that `Result` separates the automaton picture from QM.
  - Since the instructions say to answer NO when unsure, MATCH is NO.
- **FROM_WILD.** Part of the hypothesis does real work: the no-superposition clause. But it does so trivially:
  - That clause puts ψ(t) in a finite set of n rays ({phase·b_i}), and U is invertible.
  - Any orbit of a bijection on a finite set is periodic. That is pigeonhole plus invertibility, and it gives exact recurrence up to phase. You don't even need the σ-order argument.
  - The pointer-observable clause plays no role.
  - So the result restates "a finite deterministic reversible automaton is periodic", which is basic finite dynamics and is already built into the hypothesis. That counts as a restatement or known mathematics.
- **"Testable prediction" is weak.** The period can be as large as Landau's function of n. With n around exp(10^120) for the universe, exact recurrence and the ordinary QM "almost recurrence" can't be told apart in practice. So nothing physical is gained.
- **NOVELTY.** 't Hooft's own framework says this directly. The cogwheel model, his basic building block for finite deterministic systems, has N states and is exactly periodic with period N. Finite, time-reversible deterministic models are built from these cycles, and the discrete-time spectrum is a finite set of equally spaced levels, which is the same thing as exact periodicity. I ran one standard search and didn't open the book itself; the cogwheel description comes from the search summary. Exact recurrence of finite automata is textbook material.
- **Verdict:** not worth keeping.

Sources:
- [arXiv:1405.1548 ('t Hooft, CA interpretation)](https://www.arxiv.org/pdf/1405.1548v1)
- [Springer book, 't Hooft 2016](https://rd.springer.com/content/pdf/10.1007/978-3-319-41285-6.pdf)
- [Springer chapter (cogwheel / harmonic rotator period)](https://link.springer.com/chapter/10.1007/978-3-319-41285-6_12)
- [Utrecht paper on cogwheel models](https://webspace.science.uu.nl/~hooft101/gthpub/StueckelPescGtH.pdf)
