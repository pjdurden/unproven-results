# Every operator has proper closed invariant subspaces of every finite dimension

- Hypothesis: #51 Invariant subspaces on Hilbert space always exist ([file](../../hypotheses/051-invariant-subspaces-on-hilbert-space-always-exist.md), [Lean](../../formal/H051.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [051-every-operator-has-proper-closed-invariant-subspaces-of-ever-try2.lean](051-every-operator-has-proper-closed-invariant-subspaces-of-ever-try2.lean)

## Result
Assume the invariant subspace claim. Let H be a separable, infinite-dimensional complex Hilbert space, T a bounded operator on H, and n a natural number. Then T has a closed invariant subspace V with V ≠ H and dim V ≥ n.

So every operator has proper invariant subspaces of unbounded dimension. Applying the claim again and again gives a strictly increasing chain V₀ ⊊ V₁ ⊊ V₂ ⊊ ... of proper closed invariant subspaces. The chain can be extended as long as its members are finite-dimensional.

## How it follows from the hypothesis
1. (Base case, n = 0) The zero subspace is closed and T-invariant. It is proper because H is not finite-dimensional.
2. (Infinite-dimensional case) Suppose the current proper invariant subspace V is infinite-dimensional. Its rank is at least ℵ₀, which is bigger than every natural number, so V already works for n + 1.
3. (Finite-dimensional case) Suppose V is finite-dimensional, closed and T-invariant.
   - V is complete, so H = V ⊕ V^⊥.
   - V^⊥ is infinite-dimensional. If it were finite-dimensional, then V ⊔ V^⊥ = H would be finite-dimensional too.
   - V^⊥ is closed, so it is complete. It is separable because it is a subspace of a separable space.
4. V^⊥ is invariant under the adjoint T*, because ⟨u, T*w⟩ = ⟨Tu, w⟩ = 0 for u ∈ V and w ∈ V^⊥. Let R be the restriction of T* to V^⊥, viewed as a bounded operator on that Hilbert space.
5. Apply the hypothesis to R on V^⊥. This gives a closed subspace U of V^⊥ with U ≠ 0, U ≠ V^⊥ and R(U) ⊆ U.
6. Let U′ be the image of U in H, and set V′ = U′^⊥. Then:
   - V′ is closed.
   - V′ is T-invariant: for x ∈ V′ and y ∈ U we have ⟨y, Tx⟩ = ⟨T*y, x⟩ = 0, because T*y = Ry ∈ U′.
   - V′ ≠ H. Otherwise a nonzero u ∈ U, which lies in U′, would be orthogonal to itself.
   - V ⊆ V′, because U′ ⊆ V^⊥.
   - V ⊊ V′. U is closed and proper in V^⊥, so there is a nonzero w in V^⊥ orthogonal to U. This w lies in V′ but not in V.
7. If V′ is finite-dimensional, the strict inclusion V ⊊ V′ raises the dimension by at least one. If V′ is infinite-dimensional, step 2 applies. Induction on n finishes the proof.

## Why the hypothesis is needed
Taking n = 1 gives an invariant subspace that is nonzero, closed and proper, which is exactly what the hypothesis states. The theorem `reverse` below proves this direction. So proving the Result without the hypothesis would solve the invariant subspace problem for Hilbert spaces, which is still open.

The forward direction is not just plugging in the hypothesis. The hypothesis is applied to a different operator: the restriction of the adjoint T* to the orthogonal complement V^⊥. An orthogonality argument then turns the invariant subspace of that operator into a strictly larger T-invariant subspace.

```lean
/-- Every bounded operator on a separable infinite-dimensional complex Hilbert space has,
for each natural number `n`, a proper closed invariant subspace of dimension at least `n`. -/
def Result : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H],
    ¬ FiniteDimensional ℂ H →
    ∀ (T : H →L[ℂ] H) (n : ℕ),
      ∃ V : Submodule ℂ H,
        IsClosed (V : Set H) ∧ V ≠ ⊤ ∧ (n : Cardinal) ≤ Module.rank ℂ V ∧ ∀ x ∈ V, T x ∈ V
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH fails.** The headline says "proper closed invariant subspaces of every finite dimension." The Lean `Result` only gives `n ≤ Module.rank ℂ V`, a lower bound with no upper bound, and the subspace V can be infinite-dimensional. The headline's reading isn't just stronger than the Result, it's false even if the hypothesis holds. The Volterra operator has no eigenvalues, so it has no nonzero finite-dimensional invariant subspaces at all. The body text says "dim V ≥ n", which is closer, but the headline and the "unbounded dimension" chain framing still claim more than the Result. Also, `n = 0` is satisfied by V = ⊥, so that case says nothing.
- **FROM_WILD fails.** The `reverse` theorem shows that n = 1 is exactly the hypothesis. So the Result is just the hypothesis restated in an equivalent form. The forward direction is the standard trick: compress the adjoint to V^⊥ and take an orthogonal complement. It's the same step used to turn the invariant subspace property into a maximal invariant nest, so the Result adds nothing beyond the hypothesis. As for "dim ≥ n for all n": a single proper closed infinite-dimensional invariant subspace already meets every n at once. One application of the hypothesis to T gives a nonzero proper V; if V is finite-dimensional, take an infinite-dimensional one instead (e.g. the complement construction above). Either way the content is the single-step invariant subspace property.
- **NOVELTY: already known.** It's folklore that a positive answer to the invariant subspace problem makes every operator triangularizable with respect to a maximal nest. Radjavi–Rosenthal's Triangularization Lemma says that in many settings one nontrivial invariant subspace already forces triangularizability, and a maximal nest contains proper invariant subspaces of arbitrarily large rank. Nordgren–Radjavi–Rosenthal (1976) is in the same circle of equivalences. The hypothesis itself is still open; Enflo's 2023 claim hasn't been accepted.
- Searches: "invariant subspace problem equivalent every operator maximal nest Radjavi Rosenthal triangularization". Sources: [AMS Proc. 1976 geometric equivalent](https://www.ams.org/proc/1976-061-01/S0002-9939-1976-0430822-9/), [Infinite-dimensional triangularizable algebras, arXiv:1803.07214](https://arxiv.org/pdf/1803.07214), [Hadwin, Houston J. Math (transitive algebras / maximal nest under ISP)](https://www.math.uh.edu/~hjm/v017n4/0581HADWIN.pdf), [Wikipedia: Invariant subspace problem](https://en.wikipedia.com/wiki/Invariant_subspace_problem), [Wikipedia: Invariant subspace](https://Www.wikipedia.org/wiki/Invariant_subspace).
- Verdict: not worth keeping. It's an equivalent restatement of the hypothesis, and its English headline is false.
