# Classical pointer records have definite, jointly compatible values at all times

- Hypothesis: #8 Universe as a cellular automaton ([file](../../hypotheses/008-universe-as-a-cellular-automaton.md), [Lean](../../formal/H008.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [008-classical-pointer-records-have-definite-jointly-compatible-v-try2.lean](008-classical-pointer-records-have-definite-jointly-compatible-v-try2.lean)

## Result
In any world satisfying the hypothesis, define the Heisenberg-picture pointer observable A_k(s) = (U^s)† A_k U^s. It means "the value pointer k will show s Planck ticks from now". Two things then hold:

1. Any two pointer observables commute, at any two times: [A_k(s), A_l(r)] = 0 for all k, l, s, r. So there is no uncertainty relation and no measurement incompatibility among the pointer observables, and their multi-time correlations, such as Leggett-Garg sequences, are classical.
2. At every tick t, the actual state ψ(t) is an eigenvector of every A_k(s). So the present state fixes, with certainty, what every pointer will read at every future time.

In ordinary quantum mechanics neither of these holds in general. Hermitian observables need not commute, and they need not stay compatible as time passes.

## How it follows from the hypothesis
1. (`pow_step`) Determinism says U sends each b_i to a phase times b_{σ i}. By induction, U^s sends b_i to a scalar times b_{σ^s i}.
2. (`heis_eigen`) Pointer observables have definite values on ontological states, so b_{σ^s i} is an eigenvector of A_k. Then A_k U^s b_i = μ U^s b_i. Because U^s is unitary, (U^s)† U^s = 1, so A_k(s) b_i = μ b_i. Every Heisenberg pointer observable, at every time, is diagonal in the same fixed ontological basis.
3. (`eq_zero_of_basis`) Make a matrix B whose columns are the orthonormal vectors b_i. Then B†B = 1, so B is unitary and BB† = 1. Any matrix that sends every b_i to zero is therefore the zero matrix.
4. (`comm_of_basis`) If every b_i is an eigenvector of two matrices, their commutator sends every b_i to zero, so by step 3 it is zero. Applying this to A_k(s) and A_l(r) gives part 1.
5. No superposition means ψ(t) = c·b_i for some i. By step 2, ψ(t) is then an eigenvector of every A_k(s), which is part 2.

## Why the hypothesis is needed
Take a qubit with U = 1, actual state (1,0), and the single pointer observable Pauli-X. This world meets every modelling assumption of `World`. But (1,0) is not an eigenvector of X = A_0(0), so part 2 fails. Without the hypothesis, pointer observables are arbitrary Hermitian matrices and the state is an arbitrary vector, so nothing makes them commute or have definite values.

```lean
/-- Heisenberg-picture pointer observable: pointer `k` read `s` ticks later. -/
def heis (w : World) (k : Fin w.m) (s : ℕ) : Matrix (Fin w.n) (Fin w.n) ℂ :=
  star (w.U ^ s) * w.A k * w.U ^ s

def Result (w : World) : Prop :=
  (∀ (k l : Fin w.m) (s r : ℕ), heis w k s * heis w l r = heis w l r * heis w k s) ∧
  (∀ (t : ℕ) (k : Fin w.m) (s : ℕ), ∃ μ : ℂ, (heis w k s).mulVec (w.ψ t) = μ • w.ψ t)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The core statement is right: Heisenberg pointer operators commute with each other at every pair of times, and ψ(t) is an eigenvector of each of them. But the English goes beyond the Lean Result. "No uncertainty relation," "no measurement incompatibility" and especially "multi-time correlations, such as Leggett-Garg sequences, are classical" are interpretations. Result only states that the operators commute and that ψ(t) is an eigenvector. It says nothing about joint distributions of sequential measurements, invasiveness or Leggett-Garg inequalities. "The present state fixes … what every pointer will read at every future time" is fair as a reading of part 2. The other claims are added, so the answer is NO.
- **FROM_WILD.** Result is almost a restatement of the hypothesis's definitions, not a consequence of anything wild:
  - Clause 2 says every A_k is diagonal in the basis b.
  - Clause 1 says U is a permutation with phases in that basis, so U^s keeps diagonal operators diagonal.
  - Part 1 then follows because matrices diagonal in the same basis commute. That is first-year linear algebra (the `eq_zero_of_basis` and `comm_of_basis` steps).
  - Clause 3 says ψ(t) is a multiple of some b_i. Part 2 then follows in one line from "diagonal in b."
  - The content comes from putting the definitions together. Nothing physically deep about Planck-scale determinism is used: any finite permutation-with-phase unitary plus observables diagonal in the same basis gives the same result.
  - The counterexample (a qubit with Pauli-X) only shows that the hypothesis is non-vacuous. It doesn't show that the result is interesting.
- **NOVELTY.** This is 't Hooft's own definition. In the CAI, beables are operators that commute with one another at all times, and their eigenstates form the ontological basis. Under the CAI, pointer/classical observables are beables (or macroscopic functions of them). So Result restates his definitions in Heisenberg-picture form. Elze likewise treats operators diagonal on ontological states as beables.
- **Verdict:** not worth keeping. It is a tautological unpacking of the hypothesis's definitions, and the English overclaims (Leggett-Garg).
- **Search run:** "'t Hooft beables commute at all times ontological basis cellular automaton interpretation". Sources:
  - [arXiv:1405.1548](https://www.arxiv.org/pdf/1405.1548v1)
  - [CAI axioms, Sendai 2015 slides](https://www.tfc.tohoku.ac.jp/wp-content/uploads/2015/04/CAI_axioms_2015_Sendai.pdf)
  - [Elze, arXiv:1711.00324](https://www.arxiv.org/pdf/1711.00324)
  - [Hossenfelder, arXiv:1811.10992](https://arxiv.org/pdf/1811.10992)
  - ['t Hooft, arXiv:2005.06374](https://www.arxiv.org/pdf/2005.06374)
