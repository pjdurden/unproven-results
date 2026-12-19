# Every operator on a complex Hilbert space of dimension at least 2 has a nontrivial closed invariant subspace

- Hypothesis: #51 Invariant subspaces on Hilbert space always exist ([file](../../hypotheses/051-invariant-subspaces-on-hilbert-space-always-exist.md), [Lean](../../formal/H051.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [051-every-operator-on-a-complex-hilbert-space-of-dimension-at-le-try1.lean](051-every-operator-on-a-complex-hilbert-space-of-dimension-at-le-try1.lean)

## Result
Take any complex Hilbert space H that is not spanned by a single vector, so its dimension is at least 2. H may be finite or infinite dimensional, and separable or not. Then every bounded linear operator T on H has a closed invariant subspace other than {0} and H.

This is sharp. If H is spanned by one vector, it has no subspaces other than {0} and H, so the dimension condition cannot be weakened.

## How it follows from the hypothesis
1. H is nontrivial: if H were {0}, then H would equal span{0}, which the dimension condition rules out.
2. **Finite-dimensional case.** ℂ is algebraically closed, so T has an eigenvalue μ and an eigenvector v. The line span{v} is closed because it is finite dimensional. It is not {0} because v ≠ 0, and it is not H by the dimension condition. It is T-invariant because T(a v) = (a μ) v.
3. **Infinite-dimensional case.** Pick x ≠ 0 and let S be the span of the orbit {Tⁿx : n ∈ ℕ}. T maps each generator Tⁿx to the generator Tⁿ⁺¹x, so T maps S into S.
4. Let W be the closure of S. T is continuous, so T(closure S) ⊆ closure(T S) ⊆ closure S. So W is a closed T-invariant subspace, and W ≠ {0} because x = T⁰x lies in W.
5. If W ≠ H, then W is the subspace we want.
6. If W = H, then H is separable. A countable set is separable, the span of a separable set is separable, and the closure of a separable set is separable. H is infinite dimensional and complete, so the Hypothesis applies to T and gives the subspace.

## Why the hypothesis is needed
The Result implies the Hypothesis, which is the `reverse` theorem below. A separable infinite-dimensional Hilbert space is never spanned by one vector, so it meets the Result's dimension condition, and the Result then gives exactly the Hypothesis's conclusion. So the Result is equivalent to the invariant subspace problem for Hilbert spaces, and proving it outright would solve that problem.

The new content is in removing the separability and dimension restrictions. The cyclic-subspace argument reduces every nonseparable or finite-dimensional space either to an elementary case or to the separable one.

```lean
/-- Every bounded operator on a complex Hilbert space of dimension at least 2
(not spanned by a single vector), of arbitrary dimension and density character,
has a nontrivial closed invariant subspace. -/
def Result : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
    (∀ v : H, Submodule.span ℂ {v} ≠ ⊤) →
    ∀ T : H →L[ℂ] H,
      ∃ V : Submodule ℂ H,
        IsClosed (V : Set H) ∧ V ≠ ⊥ ∧ V ≠ ⊤ ∧ ∀ x ∈ V, T x ∈ V
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

1. **MATCH.** The English claim says what Result says and nothing more. For a complex Hilbert space, "not spanned by a single vector" is the same as dimension ≥ 2. It also excludes H = {0}, since {0} is the span of the zero vector. The English correctly allows any dimension and any density character. It also correctly says that dimension 1 is where the claim stops working.

2. **FROM_WILD.** Result is a restatement of the Hypothesis. The write-up proves the two are equivalent (the `reverse` direction), and the Hypothesis is exactly the case where H is separable and infinite-dimensional. The extra ground Result covers is handled by standard textbook arguments:
   - **Finite dimensions:** every operator has an eigenvector, which gives an invariant line.
   - **Non-separable spaces:** take the closed span of an orbit {Tⁿx}. It is separable, so it is a proper closed invariant subspace.

   The Hypothesis is only used to fill in the remaining case, and that case is the Hypothesis itself. The proof contains no new mathematics, and the "new content" its write-up claims is a standard reduction. It falls under "restatement or special case", so the answer is NO.

3. **NOVELTY.** The reduction is standard and appears in the problem's own source. I fetched https://en.wikipedia.org/wiki/Invariant_subspace_problem. It states "The conjecture is true if the Hilbert space H is not separable", using exactly this argument: "the norm closure of the linear orbit [x] is separable". It also treats the finite-dimensional case via eigenvectors. Every operator-theory text that introduces the problem states it only for separable infinite-dimensional spaces, for this reason.

   One caveat: the fetch summary also said the separable Hilbert-space case was "disproven". That contradicts the problem's status line, which says the question is open, and I did not check it any further. It does not affect these verdicts.

**Verdict:** not worth keeping. The result is equivalent to the hypothesis plus folklore.
