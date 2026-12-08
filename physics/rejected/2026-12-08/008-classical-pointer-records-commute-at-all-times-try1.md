# Classical pointer records commute at all times

- Hypothesis: #8 Universe as a cellular automaton ([file](../../hypotheses/008-universe-as-a-cellular-automaton.md), [Lean](../../formal/H008.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [008-classical-pointer-records-commute-at-all-times-try1.lean](008-classical-pointer-records-commute-at-all-times-try1.lean)

## Result

If 't Hooft's ontological basis exists, any two pointer observables commute in the Heisenberg picture, at any two Planck ticks:

for all pointer observables A_k, A_l and all t, s in ℕ,  A_k(t) A_l(s) = A_l(s) A_k(t),  where A(t) = (U†)^t A U^t.

So there can be no uncertainty relation between macroscopic records, whether they are read at the same moment or at different moments. All classically recorded quantities, at all times, sit inside one commuting algebra. Ordinary quantum mechanics says the opposite for many pairs. For example, the position of a free particle at one time does not commute with its position at a later time.

## How it follows from the hypothesis

1. **Completeness (`ext_of_onb`).** Make a square matrix B whose columns are the n orthonormal vectors `b i`. Orthonormality gives B†B = 1. Since B is square, BB† = 1 as well. Now suppose two matrices M and N agree on every `b i`. Then MB = NB, so M = MB B† = NB B† = N.
2. **Diagonal operators commute (`diag_comm`).** Call M *diagonal* if every `b i` is an eigenvector of M. For two diagonal operators, MN·b i = μν·b i = NM·b i. Step 1 then gives MN = NM.
3. **One time step keeps an operator diagonal (`diag_conj`).** Determinism gives U b i = c·b(σ i). Let M be diagonal, with eigenvalue μ on b(σ i). Then U†MU·b i = c μ U† b(σ i). Unitarity gives U†U = 1, so c U† b(σ i) = U†U b i = b i. Hence U†MU·b i = μ·b i. The proof never divides by c.
4. **Induction over ticks (`main`).** At t = 0 we have A_k(0) = A_k, which is diagonal by the "definite values" clause. Since A_k(t+1) = U† A_k(t) U, step 3 keeps A_k(t) diagonal for every t. Step 2 then shows that A_k(t) and A_l(s) commute.

## Why the hypothesis is needed

Take a qubit with U = 1, and use Pauli-X and Pauli-Z as the pointer observables. Both are Hermitian, so this is a valid `World`. At t = s = 0, the (0,1) entry of XZ is -1 and the (0,1) entry of ZX is 1. So XZ ≠ ZX, and the Result fails.

The proof uses the ontological basis in two places. First, it diagonalises all the pointers at once. Second, the permutation dynamics keep that diagonal form through time. Without the hypothesis, pointer observables are free to be complementary.

```lean
/-- Heisenberg-picture observable: `M` evolved by `t` elementary time steps. -/
def heis (w : World) (t : ℕ) (M : Matrix (Fin w.n) (Fin w.n) ℂ) :
    Matrix (Fin w.n) (Fin w.n) ℂ :=
  star w.U ^ t * M * w.U ^ t

/-- All pointer observables, read at any two times, commute. -/
def Result (w : World) : Prop :=
  ∀ k l : Fin w.m, ∀ t s : ℕ,
    heis w t (w.A k) * heis w s (w.A l) = heis w s (w.A l) * heis w t (w.A k)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English statement "A_k(t)A_l(s) = A_l(s)A_k(t) for all k, l, t, s with A(t) = (U†)^t A U^t" is exactly what `Result` says, and the `heis` definition matches. The extra lines ("no uncertainty relation between macroscopic records", the free-particle comparison) are commentary and add no formal claim. "All classically recorded quantities" slightly overreaches: the theorem covers only the finite family `A k` that the model designates as pointers. I'm treating that as framing, not a mismatch.
- **FROM_WILD.** The wild part is clause 3: the actual state is never a superposition, so superposition never exists in reality. The proof never uses it; the summary in "How it follows" mentions only orthonormality, the permutation step and the shared eigenbasis. Without clause 3, what's left is linear algebra. If U permutes an orthonormal basis up to phases, and every A_k is diagonal in that basis, then every Heisenberg-evolved A_k stays diagonal in it, and diagonal operators commute. That is finite-dimensional bookkeeping that follows from how the hypothesis is set up. It is also a restatement of 't Hooft's own definition: "beables" are operators with [B_i(t), B_j(t′)] = 0 for all t, t′, and "operators which are diagonal on this set of ontological states are beables." Clause 2 says the pointers are beables, and `Result` says beables commute at all times. That is the definition repeated, not a consequence. The counterexample (X and Z on a qubit) only shows that pointer observables are not automatically simultaneously diagonalizable, which is standard.
- **NOVELTY.** One search: "'t Hooft beables commute at all times ontological basis cellular automaton". The commutation of beables at all pairs of times is the defining axiom of 't Hooft's Cellular Automaton Interpretation, stated in the cited source and in his talks. The step that diagonal operators stay diagonal under a permutation evolution is stated there explicitly. Sources: [arXiv:1405.1548](https://www.arxiv.org/pdf/1405.1548v1), [CAI axioms, Sendai 2015 slides](https://www.tfc.tohoku.ac.jp/wp-content/uploads/2015/04/CAI_axioms_2015_Sendai.pdf), [arXiv:2005.06374](https://www.arxiv.org/pdf/2005.06374), [arXiv:2306.09885](https://web3.arxiv.org/pdf/2306.09885).
- **Verdict:** not worth keeping. The theorem is correct, but it restates 't Hooft's definition of beables, and the wild claim that superposition never exists does no work in the proof.
