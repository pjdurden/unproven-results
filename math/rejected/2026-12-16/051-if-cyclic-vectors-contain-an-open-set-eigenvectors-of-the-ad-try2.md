# If cyclic vectors contain an open set, eigenvectors of the adjoint decide which vectors are cyclic

- Hypothesis: #51 Invariant subspaces on Hilbert space always exist ([file](../../hypotheses/051-invariant-subspaces-on-hilbert-space-always-exist.md), [Lean](../../formal/H051.lean))
- Date: 2026-12-16
- Status: REJECTED
- Lean: [051-if-cyclic-vectors-contain-an-open-set-eigenvectors-of-the-ad-try2.lean](051-if-cyclic-vectors-contain-an-open-set-eigenvectors-of-the-ad-try2.lean)

## Result

Let T be a bounded operator on a separable complex Hilbert space H. A vector x is cyclic if the linear combinations of x, Tx, T²x, ... are dense in H.

Suppose the cyclic vectors of T contain some nonempty open set. Then, for every x in H:

**x is cyclic for T if and only if x is not orthogonal to any eigenvector of T\*.**

- **What is surprising.** The assumption is purely topological: cyclicity survives small perturbations at one vector. The conclusion is spectral: T\* has enough eigenvectors to detect every failure of cyclicity. If H is nonzero, then x = 0 is not cyclic, so T\* must have an eigenvector. Nothing in the assumption mentions eigenvalues, and in infinite dimensions an operator need not have any.
- **Model case.** Take multiplication by z on a Hilbert space of analytic functions on the disc that is also a Banach algebra with dense polynomials. The invertible elements are cyclic and form an open set. There the test says "f is cyclic when f has no zero", which is Gelfand theory. The result says the same test holds with no multiplicative structure.
- **The open set matters.** For the Volterra operator the adjoint has no eigenvectors, yet many nonzero vectors are not cyclic.

## How it follows from the hypothesis

1. If a closed T-invariant subspace contains a cyclic vector, it is all of H. So every proper closed invariant subspace misses the open set U of cyclic vectors.
2. Let x be non-cyclic. The closed span of its orbit is a proper closed invariant subspace containing x.
3. Apply Zorn's lemma to the proper closed invariant subspaces containing x. The union of a chain misses U. Since U is open, the closure of the union also misses U, so it is still proper. This gives a maximal proper closed invariant subspace M containing x.
4. Let K be the orthogonal complement of M. It is nonzero, closed and T\*-invariant. If L is a nonzero T\*-invariant subspace of K, then the complement of L is a proper closed T-invariant subspace containing M, so it equals M. Hence no nonzero vector of K is orthogonal to L.
5. Suppose K is infinite-dimensional. The hypothesis, applied to T\* restricted to K, gives a nontrivial closed invariant subspace V of K. Some nonzero vector of K is orthogonal to V, which contradicts step 4. So K is finite-dimensional.
6. A nonzero finite-dimensional complex space has an eigenvector for T\* restricted to K. It is orthogonal to M, and so to x.
7. Conversely, if y is an eigenvector of T\* orthogonal to x, then the complement of y is a proper closed T-invariant subspace containing x. So x is not cyclic.

## Why the hypothesis is needed

Step 5 is the only place where an infinite-dimensional K is excluded, and it uses the hypothesis on a space and an operator produced by Zorn's lemma, not on T itself. Without it, K could carry an operator with no nontrivial closed invariant subspace, and no eigenvector would appear.

The theorem `reverse` shows that the result cannot be proved outright without settling the invariant subspace problem. If T had no nontrivial closed invariant subspace, every nonzero vector would be cyclic, so the cyclic vectors would contain an open set. The result at x = 0 would then give an eigenvector of T\*, whose complement is a nontrivial closed invariant subspace.

The result is still not a rewording of the hypothesis. The hypothesis gives one invariant subspace and no spectral information. The result gives, for each non-cyclic vector, an eigenvector of the adjoint orthogonal to it.

```lean
/-- `x` is a cyclic vector for `T`: the linear combinations of `x, T x, T^2 x, ...`
are dense in the whole space. -/
def IsCyclicVec {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (x : H) : Prop :=
  Dense ((Submodule.span ℂ (Set.range fun n : ℕ => (T ^ n) x) : Submodule ℂ H) : Set H)

/-- If the cyclic vectors of a bounded operator `T` contain a nonempty open set, then a
vector is cyclic exactly when it is not orthogonal to any eigenvector of the adjoint. -/
def Result : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (T : H →L[ℂ] H),
    (∃ U : Set H, IsOpen U ∧ U.Nonempty ∧ ∀ u ∈ U, IsCyclicVec T u) →
    ∀ x : H, IsCyclicVec T x ↔
      ∀ (y : H) (c : ℂ), y ≠ 0 → ContinuousLinearMap.adjoint T y = c • y →
        inner ℂ y x ≠ 0
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND

NOTES:

**Verdict: do not keep. The hypothesis now appears to be refuted, and the Result is false with it.**

**Status of the hypothesis**
- The status line in the prompt ("disputed claim… still lists it as open") is out of date.
- A preprint posted 2 Dec 2026 constructs a bounded operator on ℓ² whose only closed invariant subspaces are {0} and ℓ²: https://www.alphaxiv.org/abs/2612.invariant-subspace-problem-counterexample
- It reportedly comes with a Lean 4 formalization using only the standard axioms. A third party reportedly re-checked it with the Lean kernel and with nanoda, a separate checker: https://pasqualepillitteri.it/en/news/38768/claude-invariant-subspace-problem-counterexample
- The formalization uses a variant of the paper's argument (a strong limit rather than a norm limit).
- Wikipedia now reports the Hilbert case as answered negatively and the 2023 Enflo and Neville proofs as failed: https://en.wikipedia.org/wiki/Invariant_subspace_problem
- Follow-up papers build on the counterexample, e.g. https://arxiv.org/abs/2612.11974 and https://arxiv.org/abs/2612.05976
- Caveat: I found no completed peer review. I relied on these pages and did not run the Lean code or check the construction myself.

**Why the Result fails too**
1. Let T be the counterexample. Every nonzero vector is cyclic, so the cyclic vectors contain a nonempty open set and the assumption of Result holds.
2. Take x = 0, which is not cyclic.
3. T\* has no eigenvector y, because the complement of y would be a nontrivial closed T-invariant subspace.
4. So the right side of the "iff" is vacuously true at x = 0 while the left side is false.

This is the submission's own `reverse` theorem read as a refutation. If the counterexample stands, Hypothesis → Result is true only because its premise is false.

**MATCH**
- The main English statement agrees with the Lean: same quantifiers, separable complex Hilbert space, open set of cyclic vectors, and eigenvectors of the adjoint. The zero space causes no trouble.
- The surrounding commentary is not part of Result. Its "if H is nonzero, T\* must have an eigenvector" is a correct consequence at x = 0.

**FROM_WILD**
- *In the submission's favour:* the use of the hypothesis is not decorative. It is applied to T\* restricted to a space K produced by Zorn's lemma, and no unconditional proof was possible.
- *Against, and decisive:* there is no longer a true Result for the wild claim to support.
- *Also against:* Result and Hypothesis are equivalent. Step 5 gives one direction, and x = 0 gives the other in a few lines. The extra content is a standard Zorn and orthogonal-complement argument, so "not a rewording" is oversold.

**NOVELTY**
I searched for open or nonempty-interior sets of cyclic vectors, adjoint eigenvectors as a cyclicity test, and maximal invariant subspaces of codimension 1. I did not find this exact statement. The closest work was:
- **Herrero's theorem**, as quoted in search results: a cyclic operator has a dense set of cyclic vectors iff the point spectrum of its adjoint has empty interior. This concerns density, not openness.
- **Guo–He–Hou**, "Maximal invariant subspaces for a class of operators": maximal invariant subspaces have codimension 1 in the finite-index Bergman case. I saw this only in a search summary, as the page did not load: https://www.projecteuclid.org/journals/arkiv-for-matematik/volume-48/issue-2/Maximal-invariant-subspaces-for-a-class-ofoperators/10.1007/s11512-009-0109-1.full
- **Chen–Cheng–Fang–Hou**, arXiv 2612.05976: builds Bergman invariant subspaces N ⊊ M with M/N infinite-dimensional and nothing invariant strictly between. This is exactly the infinite-dimensional gap that step 5 needs to exclude.

**What might be salvageable**
Steps 1–4 and 6–7 do not use the hypothesis. They suggest an unconditional version: if the cyclic vectors contain an open set, every non-cyclic vector lies in a maximal proper closed invariant subspace M. The eigenvector test then holds exactly when each non-cyclic vector lies in such an M of codimension 1. That would be a different submission, and probably a routine one.
