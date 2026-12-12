# Every operator on a separable Hilbert space has an orbit orthogonal to a fixed nonzero vector

- Hypothesis: #51 Invariant subspaces on Hilbert space always exist ([file](../../hypotheses/051-invariant-subspaces-on-hilbert-space-always-exist.md), [Lean](../../formal/H051.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [051-every-operator-on-a-separable-hilbert-space-has-an-orbit-ort-try1.lean](051-every-operator-on-a-separable-hilbert-space-has-an-orbit-ort-try1.lean)

## Result
Let H be a separable, infinite-dimensional complex Hilbert space and let T be a bounded operator on H. Then there are nonzero vectors x and y such that every matrix coefficient of T along the orbit of x against y is zero:

⟨Tⁿx, y⟩ = 0 for every n ≥ 0.

Equivalently, no operator has a vector x whose orbit {x, Tx, T²x, ...} has nonzero inner product with every nonzero y in some power. The statement uses only vectors and inner products, not subspaces.

## How it follows from the hypothesis
1. The hypothesis gives a closed subspace V with V ≠ {0}, V ≠ H and T(V) ⊆ V.
2. V is closed in a complete space, so V is complete. That means V has an orthogonal projection, and so V^⊥ = {0} exactly when V = H.
3. V ≠ {0}, so we can pick a nonzero x in V.
4. V ≠ H, so V^⊥ ≠ {0}, and we can pick a nonzero y in V^⊥.
5. By induction on n, Tⁿx lies in V: T⁰x = x, and T^(n+1)x = T(Tⁿx) stays in V because V is invariant.
6. Since Tⁿx is in V and y is in V^⊥, ⟨Tⁿx, y⟩ = 0.

Converse (proved below as `reverse`): suppose x and y are as in the Result. Let W be the set of z with ⟨Tⁿz, y⟩ = 0 for all n. W is a linear subspace. It is closed because it is an intersection of zero sets of continuous functionals. It is T-invariant because Tⁿ(Tz) = T^(n+1)z. It contains x, so W ≠ {0}. It does not contain y, because the case n = 0 would give ⟨y, y⟩ = 0. So W ≠ H.

## Why the hypothesis is needed
The `reverse` theorem proves the Result implies the Hypothesis. So the two are equivalent, and a proof of the Result with no assumption would solve the invariant subspace problem for Hilbert spaces, which is open. All of the content comes from the wild claim. The proof only adds Hilbert-space structure (orthogonal complements of closed subspaces) to turn a statement about subspaces into one about vectors and inner products.

```lean
/-- Every bounded operator on a separable infinite-dimensional complex Hilbert space
has a nonzero vector `x` whose whole orbit is orthogonal to some nonzero vector `y`. -/
def Result : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H],
    ¬ FiniteDimensional ℂ H →
    ∀ T : H →L[ℂ] H, ∃ x y : H, x ≠ 0 ∧ y ≠ 0 ∧ ∀ n : ℕ, inner ℂ ((T ^ n) x) y = 0
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH (NO).** The headline and the formula ⟨Tⁿx, y⟩ = 0 for all n ≥ 0 match the Lean `Result`. The "Equivalently" sentence does not. It says "no operator has a vector x whose orbit has nonzero inner product with every nonzero y in some power." That says no operator has a cyclic vector, which is false: the unilateral shift has one. The correct equivalent is "no operator has every nonzero vector cyclic." Because of that sentence, the English claims something different from `Result`, and part of what it claims is false.
- **FROM_WILD (NO).** `Result` restates the hypothesis. The write-up's own `reverse` theorem proves Result ⇔ Hypothesis, and the bridge is textbook. Given x ≠ 0, the closed span of its orbit {x, Tx, T²x, …} is a closed T-invariant subspace. It is a proper subspace exactly when some y ≠ 0 is orthogonal to the whole orbit, which is exactly when x is not cyclic. So `Result` just says "some nonzero vector is non-cyclic," the standard reformulation of the invariant subspace problem. The proof only translates the hypothesis through orthogonal complements and adds no new content. A conclusion equivalent to an open problem is not a consequence of it.
- **NOVELTY (KNOWN).** This equivalence is standard. Wikipedia's Invariant subspace problem article states it via cyclic vectors. Linear-dynamics surveys describe counterexamples as operators for which every nonzero vector is cyclic (Read's operator on ℓ¹ is one).
- **Search run:** "invariant subspace problem equivalent every nonzero vector cyclic operator".
- **Verdict:** not worth keeping. It is a known restatement of the hypothesis, and its English gloss contains a false sentence.

Sources:
- [Invariant subspace problem – Wikipedia](https://en.wikipedia.org/wiki/Invariant_subspace_problem)
- [Linear Dynamical Systems, arXiv:2007.12647](https://arxiv.org/pdf/2007.12647)
- [Sufficient conditions for the Invariant Subspace Problem, arXiv:0909.1847](https://arxiv.org/pdf/0909.1847)
