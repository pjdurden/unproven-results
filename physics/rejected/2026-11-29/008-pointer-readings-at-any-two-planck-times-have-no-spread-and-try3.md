# Pointer readings at any two Planck times have no spread, and their correlations factorize

- Hypothesis: #8 Universe as a cellular automaton ([file](../../hypotheses/008-universe-as-a-cellular-automaton.md), [Lean](../../formal/H008.lean))
- Date: 2026-11-29
- Status: REJECTED
- Lean: [008-pointer-readings-at-any-two-planck-times-have-no-spread-and-try3.lean](008-pointer-readings-at-any-two-planck-times-have-no-spread-and-try3.lean)

## Result

Take any finite-dimensional world that satisfies 't Hooft's ontological-basis hypothesis. Write A_k(t) = (U^t)† A_k U^t for pointer observable k read out after t Planck ticks, in the Heisenberg picture. Write ⟨·⟩ for the expectation value in the actual state ψ₀. Then for every pair of pointer observables j, k and every pair of times s, t:

⟨A_j(t) A_k(s)⟩ = ⟨A_j(t)⟩ ⟨A_k(s)⟩.

Two consequences follow:
- **Readings have no spread.** Take j = k and s = t. The variance ⟨A²⟩ − ⟨A⟩² is then zero, so every pointer reading at every tick has an exact value.
- **Readings at different times have no quantum correlations.** The correlation between readings at two times factorizes. The product in one order equals the product in the other order, so the commutator expectation ⟨[A_j(t), A_k(s)]⟩ is zero. That is the quantity that sets the lower bound in the Robertson uncertainty relation.

So pointer records cannot show the quantum correlations in time that violate Leggett–Garg inequalities, which test "macrorealism". Ordinary quantum mechanics does show these correlations in the same finite-dimensional setting, as the counterexample below confirms. The hypothesis therefore predicts something about two-time correlators of macroscopic records, which can in principle be measured. That says more than a claim about the state alone.

## How it follows from the hypothesis

1. **The state follows U.** By induction on `hψ`, ψ_t = U^t ψ₀ (`psi_eq`).
2. **U^t is unitary.** Powers of a unitary are unitary, so (U^t)† U^t = 1 (`unit_pow`).
3. **ψ₀ is an eigenvector of every A_k(t).**
   - Clause 3 (no superpositions) gives ψ_t = c·b_i, which is a phase times one ontological state.
   - Clause 2 (definite values) gives A_k b_i = μ b_i.
   - Together these give A_k ψ_t = μ ψ_t.
   - Then A_k(t) ψ₀ = (U^t)† A_k U^t ψ₀ = (U^t)† A_k ψ_t = μ (U^t)† U^t ψ₀ = μ ψ₀, using steps 1 and 2 (`eigen`).
4. **The state is normalized.** From `hnorm`, ⟨ψ₀, ψ₀⟩ = Σ |ψ₀ i|² = 1 (`psi0_dot`).
5. **The correlator factorizes.** Suppose A_j(t) ψ₀ = α ψ₀ and A_k(s) ψ₀ = β ψ₀. Then ⟨A_j(t) A_k(s)⟩ = αβ⟨ψ₀,ψ₀⟩ = αβ. Also ⟨A_j(t)⟩ = α and ⟨A_k(s)⟩ = β, so the two sides agree (`main`).

## Why the hypothesis is needed

Without an ontological basis, the actual state can be a real superposition of a pointer's eigenstates.

Counterexample world: a qubit with U = 1, ψ = (1, 0), and the Pauli-X pointer σₓ. Here:
- ⟨σₓ σₓ⟩ = ⟨1⟩ = 1,
- ⟨σₓ⟩² = 0.

So the correlator does not factorize, and the reading has variance 1 (`needs`). This is an ordinary quantum world, so the result fails in standard quantum mechanics. It holds only because clauses 2 and 3 together make the actual state a common eigenvector of every pointer observable in the Heisenberg picture.

```lean
/-- Heisenberg-picture observable: `A` read out after `t` Planck ticks, `(U^t)† A U^t`. -/
def heis (w : World) (A : Matrix (Fin w.n) (Fin w.n) ℂ) (t : ℕ) :
    Matrix (Fin w.n) (Fin w.n) ℂ :=
  star (w.U ^ t) * A * w.U ^ t

/-- Expectation value `⟨ψ₀| M |ψ₀⟩` in the actual state of the universe. -/
def expect (w : World) (M : Matrix (Fin w.n) (Fin w.n) ℂ) : ℂ :=
  dotProduct (star (w.ψ 0)) (M.mulVec (w.ψ 0))

/-- Two-time correlators of pointer observables factorize (in particular every pointer
reading is dispersion-free and no Leggett-Garg type temporal correlation survives). -/
def Result (w : World) : Prop :=
  ∀ (j k : Fin w.m) (s t : ℕ),
    expect w (heis w (w.A j) t * heis w (w.A k) s) =
      expect w (heis w (w.A j) t) * expect w (heis w (w.A k) s)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**MATCH (NO).** The Lean `Result` only says that the expectation of a product of two Heisenberg-picture pointer observables equals the product of their expectations, in the state ψ₀. The English is right that j = k, s = t gives zero variance, and that factorization makes ⟨[A_j(t), A_k(s)]⟩ = 0, because the two scalar products commute. But the English then claims more than the Lean states:
- **"No Leggett–Garg correlations."** Leggett–Garg concerns sequential measurements of ±1-valued observables, symmetrized correlators, and non-invasive measurability. `Result` says nothing about ±1 spectra, measurement back-action, or any LG inequality.
- **"Can in principle be measured."** ⟨A_j(t)A_k(s)⟩ is not Hermitian when the two operators don't commute, so it is not in general an observable two-time correlation.
- **The counterexample.** It is described as showing that ordinary QM has these temporal correlations. It doesn't: U = 1, both times are equal, and it only shows nonzero variance of σₓ in σ_z-up. Nothing in it is temporal or about LG.

**FROM_WILD (NO).** This is the hypothesis restated.
- Clauses 2 and 3 together say that the actual state is, at every tick, a common eigenvector of every pointer observable. Any eigenstate is dispersion-free and gives factorized expectations, which is basic linear algebra.
- The determinism/permutation clause (σ), the only part that makes this an automaton, is never used. The orthonormality of b is not used either.
- So `Result` amounts to "an eigenvector of A has a definite A-value", applied at each t through unitarity of U^t. The wild part, "superposition never exists", is simply assumed through clause 3; nothing non-trivial is derived from it.
- The formalization also misreads the source. 't Hooft says the CA interpretation reproduces the predictions of QM, with template states as superpositions used for calculation. A "prediction that differs from QM" therefore comes from the encoding (forcing ψ itself to be ontological), not from the theory.

**NOVELTY (KNOWN).** Two existing results cover it:
- Dispersion-free states factorize every correlator of observables they diagonalize. This is the standard eigenstate fact, as in von Neumann's discussion of dispersion-free states and hidden variables.
- 't Hooft explicitly states that classical/macroscopic observables have definite values on ontological states, and that this is what removes the measurement problem ([arXiv:1405.1548](https://arxiv.org/abs/1405.1548); [PDF](https://arxiv.org/pdf/1405.1548); [arXiv:1308.1007](https://www.arxiv.org/pdf/1308.1007)).

One search ("'t Hooft cellular automaton Leggett-Garg macrorealism ontological states dispersion-free") found nothing tying CA to Leggett–Garg specifically. The LG framing adds nothing anyway, since `Result` never touches LG.

**Verdict: discard.** It is a tautology dressed in Heisenberg-picture notation, with the English overselling it.

Sources: [arXiv:1405.1548](https://arxiv.org/abs/1405.1548), [arXiv:1405.1548 PDF](https://arxiv.org/pdf/1405.1548), [arXiv:1308.1007](https://www.arxiv.org/pdf/1308.1007), [arXiv:0908.3408](https://arxiv.org/pdf/0908.3408), [arXiv:1207.3612](https://arxiv.org/abs/1207.3612v2)
