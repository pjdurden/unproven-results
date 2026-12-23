# Sunflower-free layers of the cube are exponentially sparse

- Hypothesis: #59 Sunflower conjecture ([file](../../hypotheses/059-sunflower-conjecture.md), [Lean](../../formal/H059.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [059-sunflower-free-layers-of-the-cube-are-exponentially-sparse-try2.lean](059-sunflower-free-layers-of-the-cube-are-exponentially-sparse-try2.lean)

## Result

For every r there is a constant M with this property. Take natural numbers n, k, j with j ≤ k and n ≥ k + M·j. Let F be a family of k-element subsets of {0, ..., n-1} that contains no r distinct members forming a sunflower. Then F covers at most a 2^(-j) fraction of all k-subsets:

  |F| · 2^j ≤ C(n, k).

For example, in the middle layer (k = n/2, j about n/(2M)), an r-sunflower-free family has exponentially small density. Taking j = k shows that when n ≥ (M+1)k, such a family has at most C(n,k)/2^k members.

## How it follows from the hypothesis

1. **Constants.** Let C be the constant the hypothesis gives for this r, and set M = 2(C+1).
2. **Links stay sunflower-free (`link_bound`).** Fix X with |X| = k − j, and let G be the members of F that contain X. The map A ↦ A \ X is injective on G and sends G to a family L of j-sets. Suppose L had more than C^j sets. Then the hypothesis gives an r-sunflower S inside L with kernel Y. Every member of L is disjoint from X, so B ↦ B ∪ X is injective on S. It sends S to r distinct members of F whose pairwise intersections all equal Y ∪ X. That is an r-sunflower in F, a contradiction. So at most C^j members of F contain X.
3. **Double counting (`layer_bound`).** Count the pairs (X, A) with A ∈ F, X ⊆ A and |X| = k − j. Each A gives C(k, k−j) such sets X. There are C(n, k−j) possible X, and step 2 bounds the count for each one by C^j. So |F| · C(k, k−j) ≤ C(n, k−j) · C^j. The proof writes the count as a double sum of indicators and swaps the order of summation.
4. **Binomial growth (`pow_le_choose_of`).** If a·j + j ≤ N then a^j ≤ C(N, j). The proof is by induction on i ≤ j, using C(N, i+1)(i+1) = C(N, i)(N − i) and N − i ≥ a(i+1). Here a = M and N = n − k + j.
5. **Assembly (`main`).** The identity C(n,k)·C(k,k−j) = C(n,k−j)·C(n−k+j, j) and step 4 give
   |F| · 2^j · C(k,k−j) ≤ C(n,k−j)·(C+1)^j·2^j = C(n,k−j)·M^j ≤ C(n,k)·C(k,k−j).
   Dividing by C(k,k−j) > 0 finishes the proof.

## Why the hypothesis is needed

The argument turns a single-exponential bound on sunflower-free j-uniform families into a density saving. The saving is the bound on a link divided by C(n−k+j, j). With a bound of the form C^j, this ratio is at most 2^(-j) once n − k ≥ Mj, where M is a constant.

The known unconditional bounds are of order j!(r−1)^j (Erdős and Rado) and roughly (log j)^j (Alweiss, Lovett, Wu and Zhang). Neither works with a linear margin n − k ≥ Mj. The reason is that C(n−k+j, j) is only about (M+1)^j, while those bounds eventually exceed c^j for every c.

The case j = k already needs the hypothesis. It says that a k-uniform r-sunflower-free family on Mk points has at most C(Mk,k)/2^k ≤ (eM/2)^k members. That is a single-exponential bound in k, and it is not known unconditionally. Bounds of the form c^n for families on an n-point ground set give only c^(Mk) here, which is much weaker.

The Result does not obviously imply the Hypothesis. Its bound grows with n, so it does not bound families on an arbitrary ground set.

```lean
/-- Density lemma: an `r`-sunflower-free family of `k`-subsets of
`{0, ..., n-1}` has at most a `2^(-j)` fraction of the layer whenever
`j ≤ k` and `n ≥ k + M * j`, for a constant `M` depending only on `r`. -/
def Result : Prop :=
  ∀ r : ℕ, ∃ M : ℕ, ∀ n k j : ℕ, ∀ F : Finset (Finset ℕ),
    (∀ A ∈ F, A ⊆ Finset.range n ∧ A.card = k) →
    (∀ S ⊆ F, S.card = r → ¬ IsSunflowerFamily S) →
    j ≤ k → k + M * j ≤ n →
    F.card * 2 ^ j ≤ n.choose k
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: KNOWN
NOTES:
- **Match.** The English matches the Lean `Result` exactly: the same quantifiers, the condition j ≤ k, the condition n ≥ k + M·j, and the bound |F|·2^j ≤ C(n,k). The small cases of r are harmless and do not change the meaning. For r = 0 the empty set counts as a sunflower, so no family satisfies the premise and the statement is vacuous. For r = 1 the family F must be empty. For r = 2 the family F has at most one member. The two examples in the English are also correct: the middle layer, and j = k giving |F| ≤ C(n,k)/2^k when n ≥ (M+1)k. The closing comment that "the Result does not obviously imply the Hypothesis" is a fair caveat.
- **From the wild part.** The hypothesis is genuinely needed. It is applied with uniformity j, which varies, so the constant C^j has to be single-exponential uniformly in j. That is the open part of the conjecture.
  - **Links don't work unconditionally.** I checked the obvious unconditional route: the same link argument with the best known bound, about (C·r·log j)^j from Alweiss, Lovett, Wu and Zhang. It fails even if you are free to choose a smaller link size i ≤ j. In the j = k case you would need e·M·L ≥ 2^L·C·r·log k for some L ≥ 1, and that fails as k grows.
  - **Whole-cube bounds don't work either.** Bounds of the form c^n with c < 2 cover any family of subsets of an n-point set. These come from Naslund and Sawin for r = 3, and from the new preprint by Bucić, He and Lee (arXiv 2610.26686) for all r. With n = (M+1)k they give c^{(M+1)k}, which for large M is much bigger than the target C((M+1)k,k)/2^k ≈ (e(M+1)/2)^k.
  - **Conclusion.** I found no unconditional proof, and the use of the hypothesis is not decorative.
- **Novelty.** The argument is the classical Erdős–Szemerédi reduction. Their 1978 paper ("Combinatorial properties of systems of sets", JCTA 24) shows that the Erdős–Rado conjecture implies the Erdős–Szemerédi conjecture. It does this by bounding sunflower-free families layer by layer: fix a (k−j)-set, use the sunflower bound on its link, and double count. This Result is that layer-density lemma with explicit constants: a single-exponential link bound combined with C(n−k+j, j) ≥ M^j. Later papers state the reduction as known and cite Alon et al. [1, Thm 2.3] for it (see Naslund–Sawin). I could not find this exact wording, with 2^{-j} and the margin n ≥ k + Mj, stated anywhere. But the content is a routine repackaging of a 45-year-old implication, not a new consequence.
- **Verdict.** It is correct and genuinely conditional, but it is folklore. It is only worth keeping as a formalization exercise, not as a new consequence of the conjecture.
- **Searches.** One web search, "Erdős Szemerédi 1978 sunflower conjecture implies sunflower-free families subsets of [n] at most (2−ε)^n proof link double counting", plus a fetch of the arXiv abstract for 2610.26686. That fetch confirmed the paper gives only whole-cube bounds of the form c^n, with no layer-density or linear-n result. The search results did not show the double-counting step itself, so the attribution of the argument to Erdős–Szemerédi rests on how later papers describe their reduction and on my own knowledge of it.
- **Sources:**
  - [Naslund–Sawin, Upper bounds for sunflower-free sets (arXiv 1606.09575)](https://arxiv.org/abs/1606.09575v1)
  - [Forum of Mathematics, Sigma version](https://resolve-he.cambridge.org/core/journals/forum-of-mathematics-sigma/article/upper-bounds-for-sunflowerfree-sets/ED7A0DE48541FA919651E4533393CDD8)
  - [Bucić–He–Lee, Proof of the Erdős–Szemerédi sunflower conjecture (arXiv 2610.26686)](https://arxiv.org/pdf/2610.26686)
  - [Multicolor Sunflowers (arXiv 1512.00525)](https://arxiv.org/pdf/1512.00525)
