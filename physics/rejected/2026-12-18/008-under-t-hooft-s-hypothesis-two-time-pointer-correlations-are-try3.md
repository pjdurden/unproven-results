# Under 't Hooft's hypothesis, two-time pointer correlations are real and pointer-to-pointer linear response vanishes

- Hypothesis: #8 Universe as a cellular automaton ([file](../../hypotheses/008-universe-as-a-cellular-automaton.md), [Lean](../../formal/H008.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [008-under-t-hooft-s-hypothesis-two-time-pointer-correlations-are-try3.lean](008-under-t-hooft-s-hypothesis-two-time-pointer-correlations-are-try3.lean)

## Result
Take any World that satisfies the hypothesis, any two pointer observables `A_k` and `A_l`, any time `s` and any delay `d`. The Heisenberg two-time correlation function in the actual state,

C_kl(s, s+d) = ⟨ψ(0)| A_k(s+d) A_l(s) |ψ(0)⟩ = ⟨ψ(s+d)| A_k U^d A_l |ψ(s)⟩,

is a real number. Because `A_l` is Hermitian, ⟨ψ(0)|A_l(s) A_k(s+d)|ψ(0)⟩ is the complex conjugate of C. So the Kubo response function χ_kl = i⟨[A_k(s+d), A_l(s)]⟩ = -2 Im C is zero.

In physical terms: suppose you weakly kick the universe with a Hamiltonian term proportional to a pointer quantity. Then no pointer reading at any later tick changes at first order. Setting d = 0 also gives a second fact: the expectation of the commutator of any two pointer observables is zero at every time. So the Robertson uncertainty lower bound between pointer quantities always vanishes. Ordinary quantum mechanics breaks both statements with a single qubit.

## How it follows from the hypothesis
1. (`evolve`) From the step rule ψ(t+1) = Uψ(t), induction gives U^d ψ(s) = ψ(s+d).
2. (`herm_im`) For a Hermitian A and any v, the number ⟨v, Av⟩ is real. Write it as a double sum. Swapping the indices and using A_ji = conj(A_ij) flips the sign of each imaginary part, so the total equals its own negative.
3. (`eig`, part 1) By clause 3, ψ(t) = c·b_i with |c| = 1. By clause 2, A_k b_i = μ b_i. So A_k ψ(t) = μ ψ(t): every pointer quantity has a definite value on the actual state at every tick.
4. (`eig`, part 2) Orthonormality of `b` gives ⟨ψ(t), ψ(t)⟩ = c̄c. This is real, and it is nonzero because c ≠ 0.
5. (`eig`, part 3) Steps 2 to 4 give μ·c̄c = ⟨ψ(t), A_k ψ(t)⟩, which is real. Dividing by the nonzero real number c̄c shows that μ is real.
6. (`main`) Substitute in order: A_l ψ(s) = μψ(s), then U^d ψ(s) = ψ(s+d), then A_k ψ(s+d) = νψ(s+d). This gives C = μν⟨ψ(s+d), ψ(s+d)⟩. That is a product of three real numbers, so Im C = 0.

## Why the hypothesis is needed
Take a qubit with U = 1, state ψ = (1, 0), and pointer observables σ_x and σ_y. Then σ_x σ_y ψ = iσ_z ψ = iψ, so C = ⟨ψ, σ_x σ_y ψ⟩ = i, which has imaginary part 1 (`needs`). Hermiticity, unitarity and normalisation alone do not force pointer correlations to be real. What forces them is the wild part of the hypothesis: the actual state is never a superposition, and it always sits on a common eigenvector of all pointer quantities. The proof uses both clause 2 (definite pointer values) and clause 3 (no real superpositions).

```lean
/-- Heisenberg two-time correlation of pointer observables in the actual state:
`⟨ψ(s+d) | A_k U^d A_l | ψ(s)⟩ = ⟨ψ(0) | A_k(s+d) A_l(s) | ψ(0)⟩`. -/
def corr (w : World) (k l : Fin w.m) (s d : ℕ) : ℂ :=
  ∑ j, star (w.ψ (s + d) j) *
    ((w.A k).mulVec ((w.U ^ d).mulVec ((w.A l).mulVec (w.ψ s))) j)

/-- All two-time pointer correlation functions are real, so the Kubo
response `i⟨[A_k(s+d), A_l(s)]⟩ = -2 Im corr` vanishes. -/
def Result (w : World) : Prop :=
  ∀ (k l : Fin w.m) (s d : ℕ), (corr w k l s d).im = 0
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH (no).** The core English statement matches `Result`: Im C = 0 for every k, l, s and d. The Kubo identity i⟨[A_k(s+d), A_l(s)]⟩ = −2 Im C is correct for Hermitian A, and the d = 0 commutator corollary is fine. But the English goes beyond `Result`. The model runs in discrete steps and has no Hamiltonian, no perturbation, and no notion of a perturbed later state. So "weakly kick the universe… no pointer reading at any later tick changes at first order" is interpretation that was never formalized. The Robertson remark is true, but it's an empty claim, since on a joint eigenstate the pointer variances are already zero.
- **FROM_WILD (no).** Clause 3 (ψ(t) is an ontic vector up to phase) plus clause 2 (the ontic vectors are eigenvectors of every A_k) just say "the actual state is a joint eigenvector of all pointer observables at every tick." From there the result is a one-line fact of linear algebra: ⟨ψ|A_k U^d A_l|ψ⟩ = μν‖ψ‖², and Hermitian eigenvalues are real. That rewords "pointers have definite values," which is the hypothesis itself, as "pointer correlations are classical." It is a restatement, not a consequence of the wild physics. The determinism clause (the permutation σ, i.e. the automaton structure) is never used. The same conclusion holds for any toy model whose state happens to be a pointer eigenstate. And the qubit counterexample only shows that the hypothesis is non-trivial; it doesn't show the result depends on anything deep in it.
- **Extra concern.** The formalization is stronger than 't Hooft's position. Clause 3 forces the actual universe state to be an eigenstate of every macroscopic observable. That makes "no linear response" an artifact of the model, not a prediction from the cellular automaton interpretation (CAI).
- **NOVELTY (known).** 't Hooft defines beables as operators with [B_i(t), B_j(t′)] = 0 for all t and t′, diagonal in the ontic basis. Given that definition, two-time correlations of beables are classical and real and their commutator response vanishes, by construction. This is standard CAI material ('t Hooft's "classical observables are beables").
  - [arXiv:1405.1548](https://www.arxiv.org/pdf/1405.1548v1)
  - ['t Hooft, CAI axioms slides (Sendai 2015)](https://www.tfc.tohoku.ac.jp/wp-content/uploads/2015/04/CAI_axioms_2015_Sendai.pdf)
  - [arXiv:2005.06374](https://arxiv.org/pdf/2005.06374v1)
  - [Elze, arXiv:1711.00324](https://arxiv.org/pdf/1711.00324v1)
- **Verdict:** not worth keeping.
