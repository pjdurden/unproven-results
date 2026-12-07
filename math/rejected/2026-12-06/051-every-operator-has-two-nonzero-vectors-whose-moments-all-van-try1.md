# Every operator has two nonzero vectors whose moments all vanish

- Hypothesis: #51 Invariant subspaces on Hilbert space always exist ([file](../../hypotheses/051-invariant-subspaces-on-hilbert-space-always-exist.md), [Lean](../../formal/H051.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [051-every-operator-has-two-nonzero-vectors-whose-moments-all-van-try1.lean](051-every-operator-has-two-nonzero-vectors-whose-moments-all-van-try1.lean)

## Result
Let H be a separable, infinite-dimensional complex Hilbert space and let T be a bounded linear operator on H. Then there are nonzero vectors x and y in H such that every moment vanishes:

⟪Tⁿx, y⟫ = 0 for all n ≥ 0.

So for every operator there is a nonzero vector y that is orthogonal to the whole forward orbit x, Tx, T²x, ... of some nonzero vector x. Put another way, the orbit of x is not dense in any direction that y can detect.

## How it follows from the hypothesis
1. Apply the hypothesis to T. This gives a closed subspace V with V ≠ {0}, V ≠ H and T(V) ⊆ V.
2. Since V ≠ {0}, pick a nonzero x ∈ V.
3. V is closed in a complete space, so V is complete and has an orthogonal projection. That means V^⊥ = {0} would force V = H. Since V ≠ H, we get V^⊥ ≠ {0}. Pick a nonzero y ∈ V^⊥.
4. Induction on n shows that Tⁿv ∈ V for every v ∈ V. The base case is T⁰ = 1. For the step, write T^{n+1}v = Tⁿ(Tv) and use T(V) ⊆ V. In particular Tⁿx ∈ V for every n.
5. Since Tⁿx ∈ V and y ∈ V^⊥, we get ⟪Tⁿx, y⟫ = 0 for every n.

## Why the hypothesis is needed
The Result is equivalent to the hypothesis. Given x and y as in the Result, let V be the closed linear span of the orbit {Tⁿx}. Then V is closed and invariant under T. It contains x ≠ 0, and it is orthogonal to y ≠ 0, so V ≠ H. Proving the Result outright would therefore solve the invariant subspace problem for Hilbert spaces, which is open. A counterexample to the hypothesis would be a transitive operator. For such an operator the orbit of every nonzero x spans a dense subspace, so the only vector orthogonal to all the moments Tⁿx is 0, and the Result fails. The only role of the hypothesis in the proof is to supply the invariant subspace in step 1. Steps 2 to 5 turn that subspace into the pair of vectors, using orthogonal complements and induction on powers.

```lean
open scoped InnerProductSpace

/-- Every bounded operator on a separable infinite-dimensional complex Hilbert space
admits nonzero vectors `x`, `y` with all moments `⟪T^n x, y⟫` equal to zero. -/
def Result : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H],
    ¬ FiniteDimensional ℂ H →
    ∀ T : H →L[ℂ] H,
      ∃ x y : H, x ≠ 0 ∧ y ≠ 0 ∧ ∀ n : ℕ, ⟪(T ^ n) x, y⟫_ℂ = 0
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: The English accurately describes the Lean Result. It says that for every bounded T on a separable, infinite-dimensional complex Hilbert space, there are nonzero x and y with ⟪Tⁿx, y⟫ = 0 for all n ≥ 0, which is exactly what Result says. The phrase "not dense in any direction that y can detect" is loose wording but adds no extra claim.

FROM_WILD is NO because the Result restates the Hypothesis. The write-up says so itself: the converse is immediate, since the closed span of the orbit {Tⁿx} is invariant, contains x ≠ 0, and is proper because it is orthogonal to y ≠ 0. So Result ⇔ Hypothesis follows from elementary Hilbert-space facts: orthogonal complements of closed subspaces, and invariance of an orbit's closed span. Nothing new comes out of the wild part. This is the standard way of saying "T has no nontrivial invariant subspace iff every nonzero vector is cyclic," phrased with orthogonality instead. Proving it was just packaging.

NOVELTY is KNOWN. This is the textbook cyclic-vector form of the invariant subspace problem. It appears in standard references such as Radjavi–Rosenthal, *Invariant Subspaces*. Among sources I could access, arXiv:1805.03277 uses both directions in the Banach-space form: a functional that vanishes on the orbit Tⁿf of a vector in an invariant subspace. My search didn't find a source stating the exact Hilbert-space pair (x, y) wording, but it follows in a couple of lines from the cyclic-vector form. The status of the Hypothesis is still unsettled: arXiv:2411.19409 claims to refute Enflo's 2023 preprint.

Verdict: not worth keeping. It is a known equivalent reformulation of the open problem, not a consequence of it.

Searches: one web search for "invariant subspace problem equivalent nonzero x y with <T^n x, y> = 0 for all n".

Sources:
- [On quasinilpotent operators and the invariant subspace problem (arXiv:1805.03277)](https://arxiv.org/pdf/1805.03277)
- [Refuting a Recent Proof of the Invariant Subspace Problem (arXiv:2411.19409)](https://arxiv.org/pdf/2411.19409)
- [Recent perspectives on the Invariant Subspace Problem (arXiv:2507.21834)](https://arxiv.org/pdf/2507.21834)
- [Enflo preprint (arXiv:2305.15442)](https://arxiv.org/pdf/2305.15442.pdf)
- [Invariant subspace problem – Wikipedia](https://en.wikipedia.org/wiki/Invariant_subspace_problem)
