# Sunflower-free families have exponentially small density in every layer at or below the middle

- Hypothesis: #59 Sunflower conjecture ([file](../../hypotheses/059-sunflower-conjecture.md), [Lean](../../formal/H059.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [059-sunflower-free-families-have-exponentially-small-density-in-try2.lean](059-sunflower-free-families-have-exponentially-small-density-in-try2.lean)

## Result
For every r there is a positive integer M with the following property. Take any n and k with 2k ≤ n, and any family F of k-element subsets of {0,…,n−1} in which no r distinct sets form a sunflower. Then

  |F| · 2^⌊k/M⌋ ≤ C(n,k).

So in the k-th layer of the Boolean cube on n points, with n ≥ 2k, a family with no r-sunflower fills at most a 2^{−⌊k/M⌋} fraction of the layer. This fraction is exponentially small in k and does not depend on n. The statement bounds density within one layer, not the total number of sets.

## How it follows from the hypothesis
1. Fix r and take C from the hypothesis. Set D = C+1 and M = 2D. Let s = ⌊k/M⌋ and t = k − s. Then 2D·s ≤ k.
2. **Link bound.** Fix a t-set T. On the members of F that contain T, the map A ↦ A \ T is injective, and every image has size s. Suppose more than D^s ≥ C^s members of F contain T. Then the hypothesis gives r images that form a sunflower with kernel Y. Adding T back to each one gives r distinct members of F that form a sunflower with kernel Y ∪ T. This contradicts the assumption on F, so at most D^s members of F contain T.
3. **Double counting.** Count the pairs (A, T) with A ∈ F, T ⊆ A and |T| = t. Each A contains C(k,t) such sets T. Each T lies in at most D^s members of F. So |F|·C(k,t) ≤ C(n,t)·D^s.
4. **Binomial identity.** C(n,k)·C(k,t) = C(n,t)·C(n−t,k−t), and k−t = s. Cancelling C(k,t) > 0 gives |F|·C(n−t,s) ≤ C(n,k)·D^s.
5. **Lower bound on the binomial.** If m·s ≤ N then m^s ≤ C(N,s). This follows by induction from (N+1)·C(N,s) = C(N+1,s+1)·(s+1). Here n − t = n − k + s ≥ k ≥ 2D·s, so (2D)^s ≤ C(n−t,s).
6. Steps 4 and 5 together give |F|·2^s·D^s ≤ C(n,k)·D^s. Cancelling D^s gives the result.

## Why the hypothesis is needed
The argument needs the link bound when the link size s is proportional to k. At that size the bound has to beat C(n−k+s, s) ≥ (k/s)^s, which is only single-exponential in s. The classical Erdős–Rado bound s!(r−1)^s and the later (O(r log s))^s bounds grow too fast when s is proportional to k. Used in the same way, they only give density decay of order exp(−c√k) or exp(−ck/log k). A single-exponential bound C^s on sunflower-free families is exactly what yields exponentially small density, uniformly over all n ≥ 2k and for every r.

```lean
/-- For every `r` there is `M > 0` such that any family of `k`-subsets of
`{0, …, n-1}` with `2k ≤ n` containing no `r` distinct sets forming a sunflower
has density at most `2 ^ (-(k / M))` in the `k`-th layer. -/
def Result : Prop :=
  ∀ r : ℕ, ∃ M : ℕ, 0 < M ∧ ∀ n k : ℕ, 2 * k ≤ n →
    ∀ F : Finset (Finset ℕ), F ⊆ (Finset.range n).powersetCard k →
      (∀ S ⊆ F, S.card = r → ¬ IsSunflowerFamily S) →
        F.card * 2 ^ (k / M) ≤ n.choose k
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English matches `Result` exactly: same quantifiers, the condition 2k ≤ n, k-subsets of range n, no r distinct sets forming a sunflower, and |F|·2^⌊k/M⌋ ≤ C(n,k) with M > 0. "Does not depend on n" is correct. The edge cases r ≤ 2 (|F| ≤ 1) and k < M (the bound is trivial) do not make the statement empty or misleading. Nothing extra is claimed.
- **FROM_WILD.** The proof applies the hypothesis to links of size s = ⌊k/2(C+1)⌋, which grows linearly with k. That is exactly the range where the known bounds fail: Erdős–Rado s!(r−1)^s and Alweiss–Lovett–Wu–Zhang-type (O(r log s))^s are too large there. The hypothesis is used for its full strength, not as a special case.
  - I don't see an unconditional proof of `Result`. Two results cover parts of the range:
    - **When n is a large multiple of k**, the (O(r log k))^k bounds already give the density bound.
    - **When n ≤ αk**, an Erdős–Szemerédi-type c_r^n bound with c_r < 2 would cover it. That bound is known for r = 3 (Naslund–Sawin, about 1.89^n). For all r it is only claimed, in a 2026 preprint by Bucić–He–Lee (arXiv:2610.26686). I have not checked that preprint.
  - **The gap:** between those two ranges, n is a constant multiple of k up to about k·log k. Neither bound covers it, so a bound uniform over all n ≥ 2k still seems to need something like the full conjecture.
  - **Main risk to this YES:** if some known "spread" or density-increment result already covers the middle range, `Result` would be unconditional. I searched and found nothing like that, but I'm not certain.
- **NOVELTY.** The implication is essentially classical. Erdős and Szemerédi (1978) showed that the Erdős–Rado sunflower conjecture implies the (2−ε)^n bound for sunflower-free families. Their proof uses the same kind of link-plus-double-counting argument. `Result` is a version of that reduction for one layer at a time, valid for every n ≥ 2k. I didn't find this exact density statement written down, but the method and the "sunflower conjecture ⇒ exponential saving" conclusion are standard folklore. Alon–Shpilka–Umans also relate the sunflower conjecture to these variants.
- **Verdict.** The formalization is correct and honest, and the hypothesis really is needed. As mathematics it is a modest, expected corollary of a known reduction, so it is worth keeping only as a clean formal lemma, not as a new insight.
- **Searches:** "Erdős–Szemerédi sunflower conjecture (2−ε)^n follows from sunflower conjecture"; I also opened the arXiv abstract of 2610.26686.

Sources:
- https://arxiv.org/abs/2610.26686
- https://arxiv.org/abs/1606.09575v1
- https://cambridge.org/core/services/aop-cambridge-core/content/view/ED7A0DE48541FA919651E4533393CDD8/S2050509417000123a.pdf/upper_bounds_for_sunflowerfree_sets.pdf
- https://mathworld.wolfram.com/Erdos-SzemerediSunflowerConjecture.html
- https://homepages.cwi.nl/%7Elex/files/ESsunflowerconjectureCarla.pdf
- https://en.wikipedia.org/wiki/Sunflower_(mathematics)
