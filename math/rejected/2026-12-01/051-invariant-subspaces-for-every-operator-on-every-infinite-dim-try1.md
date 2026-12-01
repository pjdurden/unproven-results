# Invariant subspaces for every operator on every infinite-dimensional complex Hilbert space, separable or not

- Hypothesis: #51 Invariant subspaces on Hilbert space always exist ([file](../../hypotheses/051-invariant-subspaces-on-hilbert-space-always-exist.md), [Lean](../../formal/H051.lean))
- Date: 2026-12-01
- Status: REJECTED
- Lean: [051-invariant-subspaces-for-every-operator-on-every-infinite-dim-try1.lean](051-invariant-subspaces-for-every-operator-on-every-infinite-dim-try1.lean)

## Result
Every bounded linear operator T on any infinite-dimensional complex Hilbert space H has a nontrivial closed invariant subspace. H need not be separable. The subspace is a closed V with V ≠ {0}, V ≠ H and T(V) ⊆ V.

## How it follows from the hypothesis
1. H is infinite-dimensional, so it is not the zero space. Pick x ≠ 0. If every vector were 0, the empty set would span H and H would be finite-dimensional.
2. Split into two cases depending on whether H is separable.
3. If H is separable, the Hypothesis applies to T directly and gives the subspace.
4. If H is not separable, let S = {Tⁿx : n ∈ ℕ}, let W be the linear span of S, and let V be the closure of W.
5. V is closed, and it is not {0} because x = T⁰x lies in it.
6. V is invariant. First, T sends S into S, since T(Tⁿx) = Tⁿ⁺¹x. So W is contained in the preimage of W under T. T is continuous, so it sends the closure of W into the closure of W.
7. V ≠ H. S is countable, so it is separable. The span of a separable set is separable, so W lies inside the closure of some countable set c, and then so does the closure V. If V were all of H, then c would be dense in H and H would be separable, contradicting the case assumption.

## Why the hypothesis is needed
The Result is equivalent to the Hypothesis. Restricting the Result to separable H gives back the Hypothesis verbatim; this is the `reverse` theorem below. So a proof of the Result without the Hypothesis would solve the invariant subspace problem for Hilbert spaces, which is still open. The non-separable case is the easy part (steps 4 to 7). The separable case uses exactly what the Hypothesis supplies.

```lean
/-- Every bounded operator on every infinite-dimensional complex Hilbert space
(separable or not) has a nontrivial closed invariant subspace. -/
def Result : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
    ¬ FiniteDimensional ℂ H →
    ∀ T : H →L[ℂ] H,
      ∃ V : Submodule ℂ H,
        IsClosed (V : Set H) ∧ V ≠ ⊥ ∧ V ≠ ⊤ ∧ ∀ x ∈ V, T x ∈ V
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: The English claim says what Result says and nothing more: every bounded operator on every infinite-dimensional complex Hilbert space has a closed invariant subspace V with V ≠ {0} and V ≠ H. Separability is not required, which matches the Lean statement.

FROM_WILD is NO because Result is a restatement of the Hypothesis. The write-up itself says the two are equivalent. On separable spaces, Result is the Hypothesis word for word, and that is the only place the Hypothesis is used. It is applied directly to the given operator. The only new part is the non-separable case, which is a well-known easy fact that doesn't use the Hypothesis. Take any nonzero x. The closed span of {Tⁿx} is invariant and separable, so it can't be the whole space. Wikipedia states exactly this argument. So the "extension" adds nothing beyond the unsolved part, and the proof contributes nothing beyond the textbook non-separable remark. Not worth keeping.

Novelty: both the non-separable argument and the reduction to the separable case are standard. Wikipedia says the conjecture "is true if the Hilbert space is not separable" and gives the orbit-closure argument. A thesis on the topic says the problem is easily solved when the space is non-separable. An arXiv paper gives the invariant subspace problem as an example of a problem that is much easier in the non-separable case. Searched: "invariant subspace problem non-separable Hilbert space trivial cyclic subspace reduces to separable".

Sources:
- [Wikipedia: Invariant subspace problem](https://en.wikipedia.org/wiki/Invariant_subspace_problem)
- [TRU thesis](https://tru.arcabc.ca/_flysystem/repo-bin/2017-01/tru_1187.pdf)
- [arXiv 1504.07790](https://arxiv.org/pdf/1504.07790)
- [Enflo preprint, arXiv 2305.15442](https://arxiv.org/pdf/2305.15442.pdf)
