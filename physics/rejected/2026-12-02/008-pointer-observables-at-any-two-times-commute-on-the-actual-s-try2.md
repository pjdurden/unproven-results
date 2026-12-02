# Pointer observables at any two times commute on the actual state of the universe

- Hypothesis: #8 Universe as a cellular automaton ([file](../../hypotheses/008-universe-as-a-cellular-automaton.md), [Lean](../../formal/H008.lean))
- Date: 2026-12-02
- Status: REJECTED
- Lean: [008-pointer-observables-at-any-two-times-commute-on-the-actual-s-try2.lean](008-pointer-observables-at-any-two-times-commute-on-the-actual-s-try2.lean)

## Result
Let `A_k(s) = (U^s)† A_k U^s` be pointer observable `k` in the Heisenberg picture, meaning it is read out `s` Planck ticks later. Under the hypothesis, the actual state `ψ(t)` at every tick `t` is annihilated by every two-time commutator of pointer observables:

[A_k(s), A_l(s')] ψ(t) = 0  for all t, s, s', k, l.

So for the real state, the Robertson bound ½|⟨ψ,[A,B]ψ⟩| is zero for any two pointer readings, whether taken at the same time or at different times. There is no quantum incompatibility between macroscopic records, and the whole history of pointer values is jointly definite. In ordinary quantum mechanics this fails even for one qubit: take σ_x and σ_z as pointers and |0⟩ as the state.

## How it follows from the hypothesis
1. `psi_add`: by induction on `s` using `hψ`, ψ(t+s) = U^s ψ(t).
2. `unit_pow`: U^s is unitary (the unitary group is closed under powers), so (U^s)† U^s = 1.
3. `heis_eigen`: Clause 3 is applied at the later time t+s. It gives ψ(t+s) = c·b_i. Clause 2 gives A_k b_i = μ b_i, so A_k ψ(t+s) = μ ψ(t+s). Then A_k(s) ψ(t) = (U^s)† A_k U^s ψ(t) = (U^s)† μ ψ(t+s) = μ (U^s)† U^s ψ(t) = μ ψ(t). So the actual state at time t is an eigenvector of every Heisenberg-picture pointer observable at every later time.
4. `main`: with A_k(s)ψ = μψ and A_l(s')ψ = νψ, both A_k(s)A_l(s')ψ and A_l(s')A_k(s)ψ equal (μν)ψ, so the commutator applied to ψ is zero.

## Why the hypothesis is needed
The proof uses clause 2 (definite pointer values) and clause 3 (no real superposition) at every future time t+s, not only at the start. Clause 1 is never used. Without these clauses the result fails. In `needs`, take a qubit with U = 1, state |0⟩, and pointers σ_x and σ_z. Then (σ_xσ_z − σ_zσ_x)|0⟩ = 2|1⟩, which is not zero.

```lean
/-- Heisenberg-picture pointer observable: `A k` read out `s` ticks later. -/
def heis (w : World) (k : Fin w.m) (s : ℕ) : Matrix (Fin w.n) (Fin w.n) ℂ :=
  (w.U ^ s).conjTranspose * w.A k * w.U ^ s

/-- Every two-time commutator of pointer observables annihilates the actual state. -/
def Result (w : World) : Prop :=
  ∀ t s s' : ℕ, ∀ k l : Fin w.m,
    (heis w k s * heis w l s' - heis w l s' * heis w k s).mulVec (w.ψ t) = 0
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**1. Match.** The English statement "[A_k(s), A_l(s')] ψ(t) = 0 for all t, s, s', k, l" is exactly what `Result` says. `heis` is the standard Heisenberg picture: U^s† A U^s, which equals U^{-s} A U^s because U is unitary. The Robertson-bound remark follows directly. One line goes further than the theorem: "the whole history of pointer values is jointly definite." That is commentary, not something `Result` states, but it is not a false claim about the theorem, so I score MATCH YES. A stricter reading could penalise that sentence.

**2. From the wild part: no.**
- Clauses 2 and 3 together just say that ψ(t) is, at every time t, a simultaneous eigenvector of every pointer observable A_k. `Result` is a basic linear-algebra fact applied to that: if ψ is an eigenvector of both X and Y, then [X, Y]ψ = 0. Moving to the Heisenberg picture only uses ψ(t+s) = U^s ψ(t) and unitarity, which are modelling assumptions in `World`.
- The proof sketch itself says Clause 1, the deterministic permutation, is never used. That clause is the actual cellular-automaton content. Nothing about permutation dynamics, ontological bases or determinism enters the proof. Any closed quantum system whose state happens to stay a common eigenvector of the pointers at all times satisfies `Result`.
- So the hypothesis is used as a restatement ("the state is always a pointer eigenstate"), and the result is that assumption restated in commutator form.
- The construction is also weaker than what the hypothesis really gives. With Clauses 1 and 2, U permutes the basis b up to phases, so every A_k(s) is diagonal in b. That means the pointer observables commute at all times as full operators, not only on ψ. That operator-level statement is 't Hooft's own definition of beables, so the state-level `Result` is a weakening of something already built into the framework.

**3. Novelty: known.** In 't Hooft's cellular-automaton interpretation (CAI), beables are defined as operators that commute with each other at all times, [B(t), B(t')] = 0, and their eigenstates form the ontological basis. Pointer or classical observables are meant to be functions of beables. The fact that a common eigenvector is annihilated by commutators is textbook material.
- Search run: "'t Hooft beables commute at all times [O(t1),O(t2)]=0 cellular automaton interpretation".
- Sources: [arXiv:1405.1548](https://arxiv.org/pdf/1405.1548), [arXiv:0908.3408](https://arxiv.org/pdf/0908.3408), [CAI axioms slides, Sendai 2015](https://www.tfc.tohoku.ac.jp/wp-content/uploads/2015/04/CAI_axioms_2015_Sendai.pdf), [Springer book PDF](https://rd.springer.com/content/pdf/10.1007/978-3-319-41285-6.pdf), [arXiv:2407.13799](https://arxiv.org/html/2407.13799v1).

**Verdict: not worth keeping.** It restates Clauses 2 and 3 in commutator form, never uses the deterministic-automaton clause, and is weaker than the CAI's own beable-commutation axiom.
