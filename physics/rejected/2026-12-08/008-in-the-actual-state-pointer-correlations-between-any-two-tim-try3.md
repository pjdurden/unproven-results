# In the actual state, pointer correlations between any two times factorize

- Hypothesis: #8 Universe as a cellular automaton ([file](../../hypotheses/008-universe-as-a-cellular-automaton.md), [Lean](../../formal/H008.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [008-in-the-actual-state-pointer-correlations-between-any-two-tim-try3.lean](008-in-the-actual-state-pointer-correlations-between-any-two-tim-try3.lean)

## Result

Fix any World. Write the Heisenberg-picture pointer observable k after s ticks as
`A_k(s) = (U†)^s A_k U^s`, and write ⟨M⟩ = ⟨ψ(0)| M |ψ(0)⟩ for the expectation in the actual state of the universe. The result says that for all pointer observables k, l and all times s, t:

⟨A_k(s) A_l(t)⟩ = ⟨A_k(s)⟩ · ⟨A_l(t)⟩.

So every two-time correlation function of recorded quantities splits into a product of one-time averages. Three special cases are worth stating:
- With k = l and s = t, ⟨A²⟩ = ⟨A⟩². Every pointer quantity has zero variance at every time, so there are no quantum fluctuations in what gets recorded.
- The connected correlator ⟨A_k(s)A_l(t)⟩ − ⟨A_k(s)⟩⟨A_l(t)⟩ is zero for every pair of times. Two-time (Leggett-Garg type) correlators are therefore those of fixed numbers.
- Apply the result in both orders and subtract. This gives ⟨[A_k(s), A_l(t)]⟩ = 0, so the Kubo linear-response function of one recorded quantity to another vanishes in the actual state.

Ordinary quantum mechanics allows all three to fail.

## How it follows from the hypothesis

1. Unpack the hypothesis. It gives an ontological basis b, a permutation σ, the determinism clause U b_i = c_i b_{σ(i)}, the definite-pointer clause A_k b_i = μ b_i, and the clause ψ(0) = c b_j.
2. Unitarity in the form U†U = 1.
3. Key lemma: conjugating by U keeps a matrix diagonal on the ontological basis. Suppose M b_i = μ_i b_i for every i. Then
   U†MU b_i = U†M(c b_{σi}) = μ_{σi} U†(c b_{σi}) = μ_{σi} U†U b_i = μ_{σi} b_i.
   This step uses determinism: U sends an ontological state to an ontological state.
4. Induction on t, using step 3 and the identity U†^{t+1} A U^{t+1} = U† (U†^t A U^t) U. Each A_k(t) has every b_i as an eigenvector.
5. The actual state ψ(0) is c b_j. Steps 4 and 5 then give A_k(s) ψ(0) = μ ψ(0), A_l(t) ψ(0) = ν ψ(0), and A_k(s)A_l(t) ψ(0) = μν ψ(0).
6. Normalisation: ⟨ψ(0)|ψ(0)⟩ = Σ|ψ_i|² = 1, using z̄ z = |z|² term by term.
7. Both sides of the result therefore equal μν.

## Why the hypothesis is needed

Take a qubit with U = 1, the actual state ψ = (1, 0), and Pauli-X as the single pointer observable. All World axioms hold. Then ⟨X·X⟩ = ⟨1⟩ = 1, while ⟨X⟩ = 0, so 1 ≠ 0·0 and the result fails. This is the generic quantum situation: if the actual state is a superposition of a pointer's eigenstates, that pointer fluctuates. The proof needs all three wild clauses working together. The pointers must be diagonal on the ontological basis, the dynamics must permute that basis so the property survives to every time, and the actual state must be one ontological state rather than a superposition.

```lean
/-- Heisenberg-picture pointer observable `k` after `t` Planck ticks: `(U†)^t A_k U^t`. -/
def heis (w : World) (k : Fin w.m) (t : ℕ) : Matrix (Fin w.n) (Fin w.n) ℂ :=
  w.U.conjTranspose ^ t * w.A k * w.U ^ t

/-- Expectation value of an operator in the actual (initial) state of the universe. -/
def expect (w : World) (M : Matrix (Fin w.n) (Fin w.n) ℂ) : ℂ :=
  dotProduct (star (w.ψ 0)) (M.mulVec (w.ψ 0))

/-- All two-time correlations of pointer observables factorize into products of means. -/
def Result (w : World) : Prop :=
  ∀ k l : Fin w.m, ∀ s t : ℕ,
    expect w (heis w k s * heis w l t) = expect w (heis w k s) * expect w (heis w l t)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English headline matches `Result` exactly: for all pointer observables k, l and all times s, t, ⟨A_k(s) A_l(t)⟩ = ⟨A_k(s)⟩⟨A_l(t)⟩, with the expectation taken in ψ(0). The three special cases follow from `Result` (k=l, s=t gives zero variance; the connected correlator vanishes; swapping the order gives ⟨[A_k(s), A_l(t)]⟩ = 0). Two small overreaches in the commentary, not in the claim itself:
  - Calling the commutator result the "Kubo linear-response function" is loose. Kubo response is normally defined in an equilibrium or thermal state, not a single pure state.
  - The section "Why the hypothesis is needed" says the proof needs all three wild clauses. That is false. The determinism clause (U permutes the ontological basis) is redundant. Clause 3 holds at every t, so ψ(s) = U^s ψ(0) = c·b_i, and clause 2 then gives A_k ψ(s) = μ ψ(s). So A_k(s) ψ(0) = U†^s A_k U^s ψ(0) = μ ψ(0) without using σ at all. The proof routes through the determinism clause (the conjugation-preserves-diagonality lemma), but it doesn't need to.
- **FROM_WILD: NO.** The result restates the hypothesis in expectation-value form; it is not a consequence of it. The clauses "the actual state is always a single ontological state" and "pointers are diagonal on ontological states" together just say "the state is a joint eigenvector of every pointer at every time." For any operators, a joint eigenvector with eigenvalues μ and ν gives ⟨AB⟩ = μν = ⟨A⟩⟨B⟩. That is a one-line fact of linear algebra. The result is the textbook equivalence "eigenstate ⇔ dispersion-free" applied to a premise that already says "definite values, no superposition." The wild content is put in by hand and read back out. Nothing about Planck-scale determinism or the automaton structure (σ) does any work, as shown above. The qubit counterexample only shows that a generic state is not a pointer eigenstate, which is standard quantum mechanics.
- **NOVELTY: KNOWN.** 't Hooft defines beables as operators with [B_i(t), B_j(t′)] = 0 at all t, t′, whose eigenstates form the ontological basis. Elze describes beables as operators diagonal on the ontological states, with eigenvalues giving their physical properties. Once the operators commute at all times and the state is a basis element, dispersion-free values and factorized correlations are immediate. This is the defining property of the CA interpretation's ontic states, not a new consequence. Search: "'t Hooft cellular automaton beables commute at all times ontological basis".
- **Verdict:** don't keep it. The formalisation is correct, but the result is a restatement of the hypothesis and is already known.

Sources:
- [CAI axioms 2015 Sendai ('t Hooft slides)](https://www.tfc.tohoku.ac.jp/wp-content/uploads/2015/04/CAI_axioms_2015_Sendai.pdf)
- [arXiv:1405.1548 ('t Hooft, CAI book)](https://www.arxiv.org/pdf/1405.1548v1)
- [arXiv:1711.00324 (Elze)](https://arxiv.org/pdf/1711.00324v1)
- [arXiv:2306.09885 ('t Hooft 2023)](https://web3.arxiv.org/pdf/2306.09885)
