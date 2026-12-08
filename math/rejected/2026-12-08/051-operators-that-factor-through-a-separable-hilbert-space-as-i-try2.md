# Operators that factor through a separable Hilbert space as (injective)∘(dense range) have invariant subspaces

- Hypothesis: #51 Invariant subspaces on Hilbert space always exist ([file](../../hypotheses/051-invariant-subspaces-on-hilbert-space-always-exist.md), [Lean](../../formal/H051.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [051-operators-that-factor-through-a-separable-hilbert-space-as-i-try2.lean](051-operators-that-factor-through-a-separable-hilbert-space-as-i-try2.lean)

## Result
Let H be a separable infinite-dimensional complex Hilbert space and let K be any complex normed space. K can be a non-Hilbert Banach space, a nonseparable space, or a space that is not complete. Take bounded operators B : K → H with dense range and A : H → K injective. Then the operator T = A∘B on K has a closed invariant subspace other than {0} and K.

This applies to Banach spaces. Operators without nontrivial invariant subspaces exist on some Banach spaces, so under the hypothesis no such operator can factor through a separable Hilbert space with an injective outer factor and a dense-range inner factor.

## How it follows from the hypothesis
1. Apply the hypothesis to the operator B∘A on H. This gives a closed subspace M with {0} ≠ M ≠ H and BA(M) ⊆ M.
2. Every m in M satisfies B(Am) ∈ M. So the image A(M) lies in the preimage B⁻¹(M). That preimage is closed because B is continuous. Let N be the closure of A(M) in K. Then N ⊆ B⁻¹(M).
3. N is closed by definition. N ≠ {0}: pick a nonzero m in M. Since A is injective, Am ≠ 0, and Am lies in N.
4. N ≠ K: if N were all of K, then step 2 would give range(B) ⊆ M. Since M is closed, the closure of range(B) would lie in M. B has dense range, so M = H, which contradicts step 1.
5. N is invariant under T = AB. The set of x with ABx ∈ N is closed, since it is the preimage of a closed set under a continuous map. It contains A(M), because AB(Am) = A(BAm) and BAm ∈ M. So it contains the closure N.

## Why the hypothesis is needed
Result implies Hypothesis, and this is proved below as `reverse`. Given T on H, put λ = ‖T‖ + 1. Then A = T − λ·I is injective, because Tx = λx would force (‖T‖+1)‖x‖ ≤ ‖T‖‖x‖. Take K = H and B = I, which has dense range. An (A∘I)-invariant subspace N is T-invariant, because Tx = Ax + λx. So Result is equivalent to the invariant subspace problem for separable Hilbert space, and an outright proof of Result would settle that open problem. The content is not the Hilbert-space statement itself. Through a single application of the hypothesis it transfers to operators on arbitrary normed spaces that factor through a separable Hilbert space with these two properties.

```lean
/-- Any bounded operator on an arbitrary complex normed space `K` that factors as
`A ∘ B` through a separable infinite-dimensional complex Hilbert space `H`, with
`B : K → H` of dense range and `A : H → K` injective, has a closed invariant
subspace other than `{0}` and `K`. -/
def Result : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H],
    ¬ FiniteDimensional ℂ H →
    ∀ (K : Type) [NormedAddCommGroup K] [NormedSpace ℂ K]
      (A : H →L[ℂ] K) (B : K →L[ℂ] H),
      Function.Injective A → DenseRange B →
      ∃ N : Submodule ℂ K,
        IsClosed (N : Set K) ∧ N ≠ ⊥ ∧ N ≠ ⊤ ∧ ∀ x ∈ N, A (B x) ∈ N
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: I'd drop this one.

- **Match.** The English matches the Lean statement. K is an arbitrary complex normed space, A is injective, B has dense range, and N is a closed AB-invariant subspace that is neither {0} nor K. The remark about Banach-space counterexamples is just commentary and adds no claim.
- **From the wild part.** By the authors' own `reverse` argument, Result is *equivalent* to Hypothesis: take K = H, B = I and A = T − (‖T‖+1)I. So Result is the invariant subspace problem for Hilbert space restated in slightly more general form, which is a restatement. The hypothesis is applied exactly once, to BA, and the rest is a routine transfer. If M is invariant for BA, then the closure of A(M) is invariant for AB. Injectivity of A gives N ≠ {0}, and density of B's range gives N ≠ K. This is the standard intertwining move: A(BA) = (AB)A, so A intertwines BA with AB. It is how invariant subspaces are passed along under quasiaffinities and quasisimilarity. Saying that a Banach-space operator factoring this way through Hilbert space inherits the Hilbert-space answer adds no new mathematical content. It only re-describes the conjecture.
- **Novelty.** I found nothing that states this exact AB/BA wording. But moving invariant subspaces along injective or dense-range intertwiners is textbook operator theory (Radjavi–Rosenthal style), and it appears in the quasisimilarity literature. For example, 1109.3789 shows that for XT = T′X and a T-invariant M, the closure of XM is T′-invariant. 2409.01167 and the 2025 ISP survey use the same intertwining mechanism. I'm calling it KNOWN as a technique. I found no paper on this exact corollary, and it would not deserve one.
- **Searches.** I ran one query: "invariant subspace AB and BA operators injective dense range intertwining quasisimilar invariant subspace transfer."

Sources:
- [A note on a Halmos problem (arXiv 2409.01167)](https://arxiv.org/pdf/2409.01167)
- [Quasisimilarity of invariant subspaces for C₀ operators (arXiv 1109.3789)](https://arxiv.org/pdf/1109.3789)
- [Recent perspectives on the Invariant Subspace Problem (arXiv 2507.21834)](https://arxiv.org/pdf/2507.21834)
- [Some relationships with subnormal operators and existence of hyperinvariant subspaces (arXiv 2509.05453)](https://arxiv.org/pdf/2509.05453)
