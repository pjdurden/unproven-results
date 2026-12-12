# The cellular-automaton hypothesis forces all pointer observables to commute

- Hypothesis: #8 Universe as a cellular automaton ([file](../../hypotheses/008-universe-as-a-cellular-automaton.md), [Lean](../../formal/H008.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [008-the-cellular-automaton-hypothesis-forces-all-pointer-observa-try1.lean](008-the-cellular-automaton-hypothesis-forces-all-pointer-observa-try1.lean)

## Result
Suppose a finite quantum world satisfies 't Hooft's cellular-automaton hypothesis. Then any two of its pointer observables commute: `A k * A l = A l * A k` for all `k, l`. So no uncertainty relation can hold between two macroscopically recorded quantities. A pair like spin along x and spin along z (Pauli X and Pauli Z) cannot both be classical pointer quantities in such a world. That is true whatever the dynamics `U` and the actual history `ψ` are.

## How it follows from the hypothesis
1. Collect the ontological states into a matrix `B` whose column `i` is `b i` (`basisMat`). Orthonormality is exactly `Bᴴ B = 1` (`basisMat_orth`).
2. `B` is square, so a left inverse is also a right inverse, which gives `B Bᴴ = 1`. This is the completeness step: the ontological states span the whole space.
3. "Definite values on ontological states" gives eigenvalues `μ k i` with `A k (b i) = μ k i • b i`. Written as matrices, this is `A k * B = B * diag(μ k)` (`basisMat_eig`).
4. From steps 2 and 3, `A k = A k (B Bᴴ) = B diag(μ k) Bᴴ`. Every pointer observable is diagonal in the same basis.
5. `(B D Bᴴ)(B E Bᴴ) = B D (Bᴴ B) E Bᴴ = B (D E) Bᴴ`. Diagonal matrices commute, so `A k A l = B diag(μ k μ l) Bᴴ = B diag(μ l μ k) Bᴴ = A l A k` (`comm_of_simul`).

## Why the hypothesis is needed
The `World` structure allows any finite family of Hermitian pointer observables. In the world with `n = 2` and pointer observables Pauli X and Pauli Z, the `(0,1)` entry of `XZ` is `-1` and that of `ZX` is `1`, so the Result fails (`needs`). By the theorem above, that world cannot satisfy the hypothesis. What makes the observables compatible is the existence of a common orthonormal basis of definite classical states. Hermiticity and unitary dynamics alone do not give it.

```lean
/-- All pointer (macroscopically recorded) observables are mutually compatible. -/
def Result (w : World) : Prop :=
  ∀ k l, w.A k * w.A l = w.A l * w.A k
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English claim says what `Result` says: every pair of pointer observables commutes, for any `U` and `ψ`. "No uncertainty relation" is a fair gloss, since commuting operators give a zero Robertson bound. "X and Z cannot both be pointer quantities" is just the counterexample restated. Nothing extra is claimed.
- **The proof uses none of the wild part.** It uses only clause 2: every pointer observable has each `b i` as an eigenvector, so all the `A k` share one orthonormal eigenbasis. Determinism (`σ`), the claim that superpositions are never real (`ψ t = c • b i`) and the dynamics are all discarded. What's left is the textbook fact that operators diagonal in a shared orthonormal basis commute. Clause 2 basically assumes simultaneous diagonalizability, so `Result` restates an assumption the author wrote in, not something derived from the cellular-automaton idea. Steps 1–5 of the "derivation" are first-year linear algebra (a square matrix's left inverse is also a right inverse, and diagonal matrices commute). The `needs` counterexample only shows that X and Z don't commute, which is standard.
- **Weak spot in the modelling.** The `World` structure doesn't connect "pointer" to anything physical. Calling these observables "macroscopically recorded" is a label, and the hypothesis simply declares them definite on the ontic basis. You get the same theorem if you replace 't Hooft with any hidden-variable model whose pointer observables are diagonal in one basis.
- **Known.** 't Hooft defines "beables" as exactly the operators that are diagonal in the ontological basis and therefore commute with each other at all times. He contrasts them with "changeables" (which permute ontic states) and "superimposables" (which create superpositions). This is in arXiv:1405.1548, §5.5.1, and in his 2015 Sendai CAI axioms slides. The Result is that definition restated, with the beables renamed "pointer observables".
- **Search run:** "'t Hooft cellular automaton beables commute ontological basis changeables superimposables". It confirmed the definitions above.
- **Verdict:** not worth keeping. The Lean proof is correct, but the result is trivial and is a known definition in 't Hooft's own framework.

Sources:
- [arXiv:1405.1548 ('t Hooft, The Cellular Automaton Interpretation of QM)](https://arxiv.org/abs/1405.1548)
- [CAI axioms, Sendai 2015 slides](https://www.tfc.tohoku.ac.jp/wp-content/uploads/2015/04/CAI_axioms_2015_Sendai.pdf)
- [Springer edition of the book](https://rd.springer.com/content/pdf/10.1007/978-3-319-41285-6.pdf)
- [alphaxiv summary](https://alphaxiv.org/abs/1405.1548)
