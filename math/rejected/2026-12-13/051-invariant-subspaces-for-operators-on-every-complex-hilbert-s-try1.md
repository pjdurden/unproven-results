# Invariant subspaces for operators on every complex Hilbert space of dimension at least two

- Hypothesis: #51 Invariant subspaces on Hilbert space always exist ([file](../../hypotheses/051-invariant-subspaces-on-hilbert-space-always-exist.md), [Lean](../../formal/H051.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [051-invariant-subspaces-for-operators-on-every-complex-hilbert-s-try1.lean](051-invariant-subspaces-for-operators-on-every-complex-hilbert-s-try1.lean)

## Result
Take any complex Hilbert space H whose dimension is at least 2, meaning no single vector spans H. H may be finite-dimensional or infinite-dimensional, and it need not be separable. Then every bounded linear operator T on H has a closed subspace V, other than {0} and H, with T(V) ⊆ V.

## How it follows from the hypothesis
1. No single vector spans H, so the zero vector does not span H either. Therefore H contains a nonzero vector (`exists_ne_zero_of_dim`).
2. **Finite-dimensional case** (`fin_case`). H is nontrivial and ℂ is algebraically closed, so T has an eigenvalue μ with an eigenvector v ≠ 0. Let V be the line ℂv.
   - V is closed because it is finite-dimensional.
   - V is not {0} because v ≠ 0.
   - V is not H because of the dimension assumption.
   - V is invariant because T(cv) = (cμ)v.
3. **Infinite-dimensional and separable case.** This case is exactly the hypothesis.
4. **Non-separable case** (`nonsep_case`). Pick x ≠ 0 and let W be the linear span of the orbit {Tⁿx : n ∈ ℕ}. Let V be the closure of W.
   - T maps each Tⁿx to Tⁿ⁺¹x, so T(W) ⊆ W (`orbit_span_inv`).
   - V is closed and contains x, so V ≠ {0}.
   - T is continuous and maps W into W, so it maps the closure of W into itself (`closure_inv`).
   - W is the span of a countable set, so W is separable, and so is its closure V. If V were all of H, then H would be separable, which contradicts the case assumption.

## Why the hypothesis is needed
Steps 2 and 4 are elementary. Step 3 is the separable infinite-dimensional case of the result. That case is exactly the invariant subspace problem for Hilbert space, which is open, so Result contains the hypothesis as a sub-case. The converse proof below restricts Result to separable infinite-dimensional spaces, so Result is equivalent to Hypothesis. Proving Result outright would therefore solve the invariant subspace problem.

```lean
/-- Every bounded operator on a complex Hilbert space of dimension at least two
(no single vector spans the space), separable or not, finite-dimensional or not,
has a nontrivial closed invariant subspace. -/
def Result : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
    (∀ x : H, Submodule.span ℂ {x} ≠ ⊤) →
    ∀ T : H →L[ℂ] H,
      ∃ V : Submodule ℂ H,
        IsClosed (V : Set H) ∧ V ≠ ⊥ ∧ V ≠ ⊤ ∧ ∀ x ∈ V, T x ∈ V
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: The English statement matches the Lean Result. In Lean, "no single vector spans H" says the same thing as "dimension at least 2" (algebraic span over ℂ). It rules out H = {0}, since there span{0} = ⊥ = ⊤, and it rules out lines. The English claim doesn't overstate anything: it covers both finite and infinite dimension, separable or not, which is what Result says.

FROM_WILD is NO because Result just restates the hypothesis. The only cases it adds beyond it are known, standard ones:
- Finite-dimensional spaces: an eigenvector spans an invariant line. This is textbook linear algebra.
- Non-separable spaces: the closed span of the orbit {Tⁿx} is separable, so it is a proper closed invariant subspace. This is standard folklore.
These two cases are exactly why the invariant subspace problem is only ever stated for separable infinite-dimensional spaces. The proof uses the hypothesis only for that one case. The write-up itself shows Result ⇔ Hypothesis. So this is the open problem with its trivial cases added back on top, not a consequence of it. Nothing about Hilbert space structure is used beyond the hypothesis plus routine arguments.

NOVELTY: The Wikipedia article on the invariant subspace problem (https://en.wikipedia.org/wiki/Invariant_subspace_problem) already gives both reductions. It says "For finite-dimensional complex vector spaces, every operator admits an eigenvector, so it has a 1-dimensional invariant subspace." It also says "The conjecture is true if the Hilbert space H is not separable… the norm closure of the linear orbit [x] is separable (by construction) and hence a proper subspace." It still lists the separable case as open, and Enflo's 2023 preprint (arXiv 2305.15442) has not been accepted. I fetched only the Wikipedia page; I didn't run a broader search because that page settles the question.

Verdict: don't keep it. It's the hypothesis restated with known textbook cases added.
