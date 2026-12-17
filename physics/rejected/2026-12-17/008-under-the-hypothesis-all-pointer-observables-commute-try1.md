# Under the hypothesis, all pointer observables commute

- Hypothesis: #8 Universe as a cellular automaton ([file](../../hypotheses/008-universe-as-a-cellular-automaton.md), [Lean](../../formal/H008.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [008-under-the-hypothesis-all-pointer-observables-commute-try1.lean](008-under-the-hypothesis-all-pointer-observables-commute-try1.lean)

## Result
In any World that satisfies 't Hooft's ontological-basis hypothesis, every two pointer observables commute: `A k * A l = A l * A k` for all `k, l`. So the macroscopic, classically recorded quantities can never be complementary. No uncertainty relation holds between any two of them, and no pair can act like Pauli X and Pauli Z. The hypothesis only says that each pointer observable has a definite value on each ontological state. The Result turns that statement about single vectors into an operator identity on the whole Hilbert space. This works because the ontological states form a complete basis.

## How it follows from the hypothesis
1. From the hypothesis, take the ontological family `b`, its orthonormality relations, and the eigen-relations `A k (b i) = μ • b i`.
2. Build the matrix `B = colMat b` whose columns are the vectors `b i`. Checked entry by entry, orthonormality says exactly that `Bᴴ B = 1`.
3. `B` is square, so a left inverse is also a right inverse, and `Bᴴ B = 1` gives `B Bᴴ = 1`. This means the ontological states are complete: they span all of `ℂ^n`.
4. Column `i` of `M * B` is `M (b i)`. So if two matrices agree on every `b i`, then `M B = N B`. Multiplying on the right by `Bᴴ` gives `M = N` (lemma `eq_of_cols`).
5. Fix `k, l` and an ontological state `b i` with eigenvalues `μk, μl`. Then `(A k A l) b i = μl μk b i = μk μl b i = (A l A k) b i`, because ℂ is commutative.
6. By step 4, `A k A l = A l A k`.

## Why the hypothesis is needed
Without the hypothesis, the World structure allows any family of Hermitian pointer observables. Take a qubit with trivial dynamics and use Pauli X and Pauli Z as the two pointer observables. The `(0,1)` entry of `σx σz` is `-1`, while the same entry of `σz σx` is `+1`, so the Result fails. The observables are forced to commute only by the claim that a single basis of definite classical states makes every pointer quantity sharp.

```lean
/-- Classical pointer quantities are mutually compatible: they all commute. -/
def Result (w : World) : Prop :=
  ∀ k l : Fin w.m, w.A k * w.A l = w.A l * w.A k
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: Recommendation: drop it. This is basic linear algebra with a physics label on it.

**MATCH.** The English matches the Result (∀ k l, A k * A l = A l * A k). The extra lines ("never complementary", "no uncertainty relation", "no pair acts like X and Z") are just readings of commutation, though they go a bit far. Commuting Hermitian operators make the Robertson lower bound trivial. They do not remove every statistical spread between two observables. This is loose wording, not a claim beyond the Result.

**FROM_WILD: NO.** The proof uses only clause 2 (each b i is an eigenvector of each A k) plus orthonormality, which gives completeness. Clause 1 (deterministic permutation dynamics σ) and clause 3 (the real state is never a superposition) are destructured and never used. Those two clauses are the wild part of 't Hooft's claim. What's left is "the pointer observables have a common orthonormal eigenbasis ⇒ they commute." That is the easy direction of the textbook theorem that commuting normal matrices are simultaneously unitarily diagonalizable. The hypothesis is therefore used only in a trivial way, and the Result is a restatement of an assumption. Defining "classical observables" as operators that are diagonal in a shared basis builds in commutation by definition. The counterexample under "why the hypothesis is needed" only shows that the assumption is not vacuous. It does not show the Result rests on determinism or on the absence of superposition. The Result would hold unchanged in any World where the A k happen to share an eigenbasis, deterministic or not.

**NOVELTY: KNOWN.** 't Hooft states this himself. Beables are diagonal in the ontological basis and "they always commute, at all times." The talk slides and later CAI papers say the same: the eigenstates of the beables form the ontic basis, and in an ontological theory the observables that describe the evolution law should commute. The changeables, which do not commute, are the operators outside this class.
Search: "'t Hooft cellular automaton beables commute ontological basis observables commute".
Sources:
- [arXiv:1405.1548 (CAI book/review)](https://arxiv.org/pdf/1405.1548)
- [arXiv:1405.1548v1](https://www.arxiv.org/pdf/1405.1548v1)
- [CAI axioms, 2015 Sendai talk](https://www.tfc.tohoku.ac.jp/wp-content/uploads/2015/04/CAI_axioms_2015_Sendai.pdf)
- [arXiv:2306.09885](https://web3.arxiv.org/pdf/2306.09885)
- [arXiv:2005.06374](https://www.arxiv.org/pdf/2005.06374)
