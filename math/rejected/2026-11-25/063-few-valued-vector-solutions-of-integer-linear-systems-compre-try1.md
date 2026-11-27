# Few-valued vector solutions of integer linear systems compress to middle-range solutions modulo (k+1)M

- Hypothesis: #63 Lonely runner conjecture ([file](../../hypotheses/063-lonely-runner-conjecture.md), [Lean](../../formal/H063.lean))
- Date: 2026-11-25
- Status: REJECTED
- Lean: [063-few-valued-vector-solutions-of-integer-linear-systems-compre-try1.lean](063-few-valued-vector-solutions-of-integer-linear-systems-compre-try1.lean)

## Result
Let C be any integer matrix with finitely many columns, indexed by E (the row index F may be infinite). Suppose the homogeneous system C x = 0 has a solution whose entries are nonzero vectors in ℤⁿ, and that, up to sign, at most k different vectors occur. Then there are a positive integer M and integers y_e with

- M ≤ y_e ≤ kM for every e, and
- C y ≡ 0 modulo (k+1)M.

When C is the incidence matrix of a directed graph, this says the following. A nowhere-zero ℤⁿ-valued flow using k values up to sign, in any dimension n, yields a cyclic flow modulo (k+1)M whose values all stay at circular distance at least M from 0. The result covers all integer matrices, not only graphic ones, and the bound does not depend on n, on the sizes of the vectors, or on C.

## How it follows from the hypothesis
1. Dimension collapse (`exists_weight`). Choose integer weights w such that L(u) = Σ w_i u_i is nonzero on every x_e. This is done by induction on finite sets of vectors, replacing w by Bw + (a unit vector) with B large. The scalars L(x_e) still solve the system.
2. Sign merging. The set D of absolute values |L(x_e)| consists of positive integers and has at most k elements, because opposite vectors give the same absolute value.
3. Lonely runner (`lonely_time`). Apply the hypothesis to a runner of speed 0 and runners with the distinct speeds in D. This gives a real time t such that, for each d in D, td lies in [F_d + 1/(k+1), F_d + 1 - 1/(k+1)] for some integer F_d.
4. Rational rounding (`core`). Move t back to the largest of the numbers (F_d + 1/(k+1))/d, attained at some d₀. All constraints still hold, and the new time is exactly a/((k+1)d₀) with a = (k+1)F_{d₀} + 1. Put M = d₀. Then ad - (k+1)M F_d lies in [M, kM] for every d in D.
5. Signs restored (`sign_fix`). The interval [M, kM] is symmetric under r ↦ (k+1)M - r, so negative values L(x_e) also have residues in it.
6. Reassembly. Let y_e be the residue of a·L(x_e) found above. Since y is a multiple of a solution, modulo (k+1)M, it solves the system modulo (k+1)M.

## Why the hypothesis is needed
Take n = 1, E = Fin k, and x = (d₁, ..., d_k) with distinct positive integers of gcd 1. Let the rows of C be all integer relations satisfied by x. Choose integers u_i with Σ u_i d_i = 1. The vectors d_j e_i - d_i e_j are relations, so any solution y modulo N satisfies d_j y_i ≡ d_i y_j. Multiplying by u_j and summing over j gives y_i ≡ d_i a with a = Σ u_j y_j. So the conclusion forces all d_i a/N to lie at distance at least 1/(k+1) from the integers. This is the lonely runner property for arbitrary integer speeds, relative to a stationary runner, and it is open for large k. Easier arguments such as greedy colouring or measure bounds give only weaker separation. This paragraph is an informal explanation and is not formalized below.

```lean
/-- If an integer linear system has a solution by nonzero integer vectors taking at most
`k` values up to sign, then for some `M > 0` it has a solution modulo `(k+1) * M`
with every entry in the middle range `[M, k * M]`. -/
def Result : Prop :=
  ∀ (n k : ℕ) (E F : Type) [Fintype E] (C : F → E → ℤ)
    (x : E → Fin n → ℤ) (g : Fin k → Fin n → ℤ),
    (∀ e, x e ≠ 0) →
    (∀ e, ∃ j, x e = g j ∨ x e = -g j) →
    (∀ f i, ∑ e, C f e * x e i = 0) →
    ∃ (M : ℤ) (y : E → ℤ), 0 < M ∧
      (∀ e, M ≤ y e ∧ y e ≤ (k : ℤ) * M) ∧
      ∀ f, (((k : ℤ) + 1) * M) ∣ ∑ e, C f e * y e
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:

**MATCH.** The English is faithful.
- "At most k vectors up to sign" is the family g : Fin k → ℤⁿ. Distinctness is not required, and spare slots can be padded.
- F is arbitrary, so it may be infinite.
- The edge cases are harmless. If k = 0 or n = 0, then E is empty and the statement is vacuous.
- The flow reading is a correct specialization to incidence matrices.
- "Compress" and the "Why the hypothesis is needed" paragraph are gloss. The latter is labelled as unformalized.

**FROM_WILD.** The dependence on the hypothesis is real, but Result is a disguised restatement of it, which the criterion marks as NO.
- *Result implies the hypothesis.* The author's own argument takes n = 1, E = Fin k, x = (d₁,…,d_k) with gcd 1, and C the matrix of all integer relations. Solutions modulo N = (k+1)M are then exactly y = a·d mod N. So the conclusion says that some time a/N keeps every d_i·a/N at distance at least 1/(k+1) from the integers. This is the integer-speed lonely runner conjecture, which is known to be equivalent to the real-speed version (arXiv 2409.20160). Result is therefore equivalent to the hypothesis.
- *The hypothesis implies Result.* This is one application of the conjecture to the distinct |L(x_e)| and a stationary runner, followed by rational rounding. The output is literally y = a·L(x) modulo (k+1)M.
- *The added generality does no work.* A multiple of a solution is a solution modulo anything, so C plays no role. The case of general n reduces to n = 1 by a generic integer projection. Infinite F and arbitrary E add nothing. Sign merging uses only the symmetry of the interval.
- *Conclusion.* What remains is the known discrete form of the conjecture (some a gives residues in [M, kM] modulo (k+1)M), placed inside the solution set of a linear system. It has no independent consequence.
- *Counterpoint.* Result does not follow from known mathematics, precisely because it is equivalent to the conjecture. It fails as a restatement, not as a triviality.
- *The graph case is weaker still.* Integer flows of this kind are already covered for graphs by Seymour's six-flow theorem when k ≥ 5 and by known cases of the conjecture for k ≤ 4 (Bienia et al., below). The advertised flow interpretation therefore probably needs no open case. I did not check the passage from their flow with values in {1,…,k} to the circular form in detail, though taking M = 1 appears to give it directly. Only the non-graphic matrices carry open content, and the ones shown to do so encode the conjecture itself.

**NOVELTY.** I ran three searches: "Flows, view obstructions, and the lonely runner" with regular matroids; integer speeds with residues in [M, kM] modulo (k+1)M; and ℤⁿ-valued few-valued flows with the lonely runner. I did not find the exact statement for arbitrary integer matrices and vector entries. I read search summaries only, not the full text of the papers.

The closest prior art is very close. Bienia, Goddyn, Gvozdjak, Sebő and Tarsi (JCTB 72, 1998) prove that a graph with a nowhere-zero flow of at most k different values has one with values in {1,…,k}, using the lonely runner for k ≤ 4. The search summaries also report that a lonely runner solution implies a theorem on nowhere-zero flows in regular matroids. The present statement is a routine modular extension of that implication.

URLs:
- [Bienia et al., ScienceDirect](https://www.sciencedirect.com/science/article/pii/S0095895697917706)
- [Bienia et al., Tel Aviv University](https://cris.tau.ac.il/en/publications/flows-view-obstructions-and-the-lonely-runner/)
- [The Lonely Runner Conjecture turns 60](https://arxiv.org/pdf/2409.20160)
- [Wikipedia, Lonely runner conjecture](https://en.wikipedia.org/wiki/Lonely_runner_conjecture)
