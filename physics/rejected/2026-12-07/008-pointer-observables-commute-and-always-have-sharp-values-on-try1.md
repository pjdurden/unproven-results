# Pointer observables commute and always have sharp values on the actual state

- Hypothesis: #8 Universe as a cellular automaton ([file](../../hypotheses/008-universe-as-a-cellular-automaton.md), [Lean](../../formal/H008.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [008-pointer-observables-commute-and-always-have-sharp-values-on-try1.lean](008-pointer-observables-commute-and-always-have-sharp-values-on-try1.lean)

## Result
Assume the cellular-automaton hypothesis holds for a finite quantum world. Then two things follow:

1. **No complementarity among recorded quantities.** Every pair of pointer observables commutes: `A k * A l = A l * A k`. So no uncertainty relation can hold between any two macroscopic, classically recorded quantities.
2. **No measurement randomness.** At every Planck tick `t`, the actual state `ψ t` is an eigenvector of every pointer observable. Every recorded quantity therefore has a sharp value in the real state of the universe. The Born-rule spread of outcomes is zero. Any apparent quantum randomness in pointer readings comes only from our statistical description.

Part 1 is the less obvious one. The hypothesis never relates two observables to each other. It only says how each one acts on the ontological states. Commutation follows because the ontological basis is complete.

## How it follows from the hypothesis
1. Put the ontological states `b i` as the columns of a matrix `B`, so that `B r i = b i r`. Because the `b i` are orthonormal, `Bᴴ B = 1` (lemma `BhB`).
2. In finite dimension a left inverse is also a right inverse, so `B Bᴴ = 1`. This step uses the completeness of the ontological basis. In the proof, `B` is invertible because its determinant is a unit, and `B⁻¹ = Bᴴ`.
3. "Definite values" says `A k (b i) = μ k i • b i`. Read column by column, this is `A k * B = B * diag(μ k)` (lemma `col_eq`).
4. Combining steps 2 and 3: `A k = A k (B Bᴴ) = B diag(μ k) Bᴴ`.
5. Because `Bᴴ B = 1`, the product `(B D Bᴴ)(B E Bᴴ)` equals `B diag(d·e) Bᴴ`. Diagonal entries commute, so any two pointer observables commute (lemma `conj_comm`).
6. "No real superpositions" gives `ψ t = c • b i`. By linearity and the eigen-relation, `A k (ψ t) = c • μ • b i = μ • ψ t`.

## Why the hypothesis is needed
Take the world with `n = 2`, the static state `(1, 0)` and the single pointer observable Pauli-X. This state is a superposition of the eigenstates of X, so it is not an eigenvector of X. The second clause of the Result therefore fails, and `needs` proves this. Ordinary quantum mechanics also allows pointer observables that do not commute, such as X and Z, and those would break the first clause.

```lean
/-- In every world: all pointer observables commute pairwise, and at every tick the actual
state is an eigenstate of every pointer observable (sharp, dispersion-free outcomes). -/
def Result (w : World) : Prop :=
  (∀ k l, w.A k * w.A l = w.A l * w.A k) ∧
  (∀ t k, ∃ μ : ℂ, (w.A k).mulVec (w.ψ t) = μ • w.ψ t)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
**Match.** Both claims in the English text say what `Result` says: the pointer observables commute pairwise, and `ψ t` is an eigenvector of every `A k` at every tick. Two small problems, neither of which changes the formal content:
- "Any apparent quantum randomness in pointer readings comes only from our statistical description" is interpretation, not something the theorem states.
- The text refers to a theorem called `needs`, but the counterexample theorem is actually named `notAlways`.

**From the wild part.** No. The result is a restatement of two clauses of the hypothesis plus textbook linear algebra.
- **Clause 2** of `Hypothesis` says every `A k` has each vector of a fixed orthonormal basis `b` as an eigenvector. That means every `A k` is diagonal in the same complete orthonormal basis. Matrices that are all diagonal in one basis commute. This is the standard "simultaneously diagonalizable ⇒ commuting" fact, and for Hermitian matrices the two conditions are equivalent. So part 1 of the Result restates clause 2. Calling it "the less obvious one" oversells it: the "completeness" step is just that a square matrix with orthonormal columns is unitary.
- **Clause 3** says `ψ t = c • b i`, and clause 2 says `b i` is an eigenvector of each `A k`. Part 2 follows in one line.
- **The wild part goes unused.** The deterministic permutation dynamics (`σ`, `U b i = c b(σ i)`) is the actual "cellular automaton" content, and the proof never uses it. The `notAlways` proof explicitly discards it (`obtain ⟨b, -, σ, -, …⟩`). Clause 1 (orthonormality) is used only as linear algebra. The result would hold for any model, deterministic or not, in which the pointers are diagonal in some basis and the state is always one of those basis vectors. In effect the hypothesis assumes the pointers are definite on the ontic states, then concludes they are definite on the actual state. Nothing about the automaton is derived.
- **The counterexample is fine but trivial.** It only shows that ordinary quantum mechanics allows states that are not eigenvectors, which is the definition of superposition.

**Novelty.** This is known, both as mathematics and inside 't Hooft's framework. In the Cellular Automaton Interpretation, "beables" are by definition operators diagonal in the ontological basis, which commute at all times. Classical or macroscopic states are taken to be ontological, so pointer observables are beables with sharp values. That is the assumption encoded in clause 2, not a consequence of it.
- Search used: "'t Hooft cellular automaton interpretation beables commute macroscopic pointer observables classical states ontological basis".
- Mathematical fact: simultaneous diagonalization ⇔ commutation for normal matrices (standard linear algebra, e.g. Horn & Johnson).

**Verdict:** not worth keeping. It is formally correct but adds nothing beyond the hypothesis as encoded.

Sources:
- ['t Hooft, The Cellular Automaton Interpretation of QM, arXiv:1405.1548](https://www.arxiv.org/pdf/1405.1548v1)
- ['t Hooft, CAI axioms (Sendai 2015 slides)](https://www.tfc.tohoku.ac.jp/wp-content/uploads/2015/04/CAI_axioms_2015_Sendai.pdf)
- ['t Hooft, Deterministic QM: the mathematical equations, arXiv:2005.06374](https://www.arxiv.org/pdf/2005.06374)
- ['t Hooft, Ontology in quantum mechanics, arXiv:2107.14191](https://arxiv.org/pdf/2107.14191.pdf)
- [Elze, arXiv:1711.00324](https://arxiv.org/pdf/1711.00324v1)
