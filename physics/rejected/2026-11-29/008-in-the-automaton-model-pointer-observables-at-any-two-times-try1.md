# In the automaton model, pointer observables at any two times commute

- Hypothesis: #8 Universe as a cellular automaton ([file](../../hypotheses/008-universe-as-a-cellular-automaton.md), [Lean](../../formal/H008.lean))
- Date: 2026-11-29
- Status: REJECTED
- Lean: [008-in-the-automaton-model-pointer-observables-at-any-two-times-try1.lean](008-in-the-automaton-model-pointer-observables-at-any-two-times-try1.lean)

## Result
For each pointer observable `A k` and each number of Planck ticks `t`, define the Heisenberg-picture observable `A_k(t) = (U^t)† A_k U^t`. **Result:** any two of these commute. That is, `A_k(s) A_l(t) = A_l(t) A_k(s)` for all `k`, `l`, `s`, `t`.

Physically, this means the macroscopic records at all times can be measured together. No two pointer quantities are complementary, whether at the same time or at different times, so no Heisenberg uncertainty relation applies between them. The full history of the record is one classical stochastic process with no interference terms. Ordinary quantum mechanics does not guarantee this, since it allows non-commuting Hermitian pointer observables such as σx and σz.

## How it follows from the hypothesis
1. **An orthonormal family is a complete basis.** Put the `n` orthonormal vectors `b i` into the columns of a matrix `B`. Orthonormality says `B†B = 1`. So `B` is invertible with inverse `B†`, which gives `BB† = 1`. So if two matrices agree on every `b i`, they are equal (`ext_of_onb`).
2. **Matrices with a shared eigenbasis commute.** Suppose every `b i` is an eigenvector of both `X` and `Y`. Then `XY b_i = μν b_i = YX b_i`. By step 1, `XY = YX` (`comm_of_common_eigen`).
3. **Determinism carries over to many steps.** By induction on `t`, the permutation clause shows that `U^t b_i` is a scalar multiple of a single ontological state `b_j` (`pow_onb`).
4. **Powers of `U` are unitary**, so `(U^t)† U^t = 1` (`pow_unitary`).
5. **Every `A_k(t)` is diagonal in the ontological basis.** Write `U^t b_i = c b_j`. The definiteness clause gives `A_k b_j = μ b_j`, so `A_k U^t b_i = μ U^t b_i`. Applying `(U^t)†` and using step 4 gives `A_k(t) b_i = μ b_i` (`heis_eigen`).
6. Steps 2 and 5 together give the Result (`main`).

## Why the hypothesis is needed
Without the hypothesis the Result fails. Take a qubit with trivial dynamics and use both σx and σz as pointer observables. Both are Hermitian, so this is a valid `World`. At `s = t = 0` the Result would require σx σz = σz σx. But the (0,1) entry of σx σz is -1, while the same entry of σz σx is 1 (`needs`).

The proof uses two clauses of the hypothesis: deterministic permutation dynamics and definite pointer values on ontological states. Together they force all the `A_k(t)` to share one eigenbasis.

```lean
/-- Heisenberg-picture pointer observable `k` after `t` Planck ticks: `(U^t)† A_k U^t`. -/
def heis (w : World) (k : Fin w.m) (t : ℕ) : Matrix (Fin w.n) (Fin w.n) ℂ :=
  Matrix.conjTranspose (w.U ^ t) * w.A k * w.U ^ t

/-- All pointer observables, at all pairs of times, commute. -/
def Result (w : World) : Prop :=
  ∀ (k l : Fin w.m) (s t : ℕ), heis w k s * heis w l t = heis w l t * heis w k s
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The Lean `Result` says that every pair of Heisenberg-picture pointer observables `(U^t)† A_k U^t`, taken at any two times, commutes. The English states the same thing. The physics gloss goes a bit further than the formal statement: "one classical stochastic process with no interference terms" is an interpretation. Still, it is the standard reading of a set of observables that all commute, so I don't count it as a mismatch.
- **FROM_WILD: NO.**
  - The wild part is clause 3: the real state is never a superposition of ontological states. The proof of Result never uses it. The writeup says so itself: only the clauses on permutation dynamics and definite pointer values are used.
  - Those two clauses only say that (a) all `A_k` are diagonal in one orthonormal basis, and (b) `U` is a permutation of that basis with phases. Given those, a Heisenberg-evolved diagonal operator is still diagonal in the same basis. Diagonal operators always commute. This is basic linear algebra, steps 1–6 of the writeup.
  - The result is also close to a restatement of the definitions. In 't Hooft's framework, a "beable" is defined as an operator that satisfies [B_i(t), B_j(t′)] = 0 for all t and t′. The ontological basis is defined as their shared eigenbasis. So the hypothesis declares the pointer observables to be beables, and the Result reads back the defining property of beables.
  - The `needs` counterexample (σx and σz) only shows that a commutation assumption is needed. It does not show that anything wild is needed.
- **NOVELTY: KNOWN.** The commutation of beables at all times is the defining axiom of 't Hooft's Cellular Automaton Interpretation, stated explicitly in the source book and in his talks. One search ("'t Hooft beables commute at all times cellular automaton") confirmed this.
- **Verdict:** Not worth keeping. It is a definitional tautology dressed up as a consequence, and it does not touch the "no superposition" claim.

Sources:
- [arXiv:1405.1548, 't Hooft, *The Cellular Automaton Interpretation of QM*](https://arxiv.org/pdf/1405.1548)
- [ar5iv HTML of 1405.1548](https://ar5iv.labs.arxiv.org/html/1405.1548)
- ['t Hooft, CAI axioms (Sendai 2015 slides)](https://www.tfc.tohoku.ac.jp/wp-content/uploads/2015/04/CAI_axioms_2015_Sendai.pdf)
- ['t Hooft, QM Bergen 2021 slides](https://indico.cern.ch/event/868021/contributions/4615565/attachments/2362885/4033937/QM_Bergen_2021.pdf)
