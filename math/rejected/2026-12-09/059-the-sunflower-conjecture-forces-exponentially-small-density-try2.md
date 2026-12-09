# The sunflower conjecture forces exponentially small density on linear-size ground sets

- Hypothesis: #59 Sunflower conjecture ([file](../../hypotheses/059-sunflower-conjecture.md), [Lean](../../formal/H059.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [059-the-sunflower-conjecture-forces-exponentially-small-density-try2.lean](059-the-sunflower-conjecture-forces-exponentially-small-density-try2.lean)

## Result

Fix any number of petals r and any base b. There is a constant D, depending only on r and b, with this property: for all n and k with n ≥ D·k, every family F of k-element subsets of {0, …, n−1} that contains no r-sunflower satisfies

  |F| · b^k ≤ C(n, k).

So once the ground set is at least a fixed constant multiple of k, a sunflower-free family covers at most a b^(−k) fraction of all k-subsets. The base b can be as large as you like.

The best unconditional bounds are about (c·r·log k)^k (Alweiss, Lovett, Wu, Zhang and later work). Combined with C(n, k) ≥ (n/k)^k, they give a b^(−k) density bound only when n ≥ D·k·log k. The conjecture removes the log k factor, which brings the bound down to the linear regime n = Θ(k). In that regime the trivial bound C(n,k) ≤ (e n/k)^k is already single-exponential, so the statement has content only because the decay b^(−k) can be made arbitrarily fast. The Result only constrains families whose ground set has at least D·k points, and it controls them through C(n, k). It gives no bound in terms of k alone.

## How it follows from the hypothesis

1. **Counting from the conjecture** (`card_le_of_free`). Fix r and take C from the Hypothesis. Suppose a k-uniform family F has no r-sunflower. Then |F| ≤ C^k, because if C^k < |F| the Hypothesis gives an r-member sunflower inside F, which is a contradiction.
2. **Pascal step** (`choose_mul_le`). For all a, k and m, C(a, k)·m ≤ C(a+m, k+1). The proof is by induction on m. Pascal's rule gives C(a+m+1, k+1) = C(a+m, k) + C(a+m, k+1). The first term is at least C(a, k) by monotonicity, and the second is at least C(a, k)·m by induction.
3. **Binomial lower bound** (`pow_le_choose_mul`). For all m and k, m^k ≤ C(m·k, k). This follows by induction on k from step 2 with a = m·k.
4. **Monotonicity.** If n ≥ m·k, then C(m·k, k) ≤ C(n, k).
5. **Choice of D** (`main`). Set D = b·C. Then |F|·b^k ≤ C^k·b^k = (bC)^k ≤ C(bC·k, k) ≤ C(n, k).

## Why the hypothesis is needed

Without the conjecture, the best known upper bound for r-sunflower-free k-uniform families grows like (log k)^k times an exponential. That is far larger than (bC)^k, so step 5 would need n ≥ D·k·log k rather than n ≥ D·k. Link-and-averaging refinements of the unconditional bound give, when n = Θ(k), only a density decay like exp(−k/polylog k), not b^(−k) for every b. Results on the Erdős–Szemerédi problem bound the whole family by (2−ε)^n. When k ≤ n/D and D is large, C(n, k) is already below (2−ε)^n, so those results say nothing in this regime. The single-exponential bound C^k, which is exactly the wild part, is what makes the density decay at every exponential rate in the linear regime.

```lean
/-- For every number of petals `r` and every base `b` there is `D` such that,
whenever `n ≥ D * k`, every family of `k`-subsets of `{0, ..., n-1}` with no
`r`-sunflower occupies at most a `b ^ (-k)` fraction of all `k`-subsets. -/
def Result : Prop :=
  ∀ r b : ℕ, ∃ D : ℕ, ∀ n k : ℕ, D * k ≤ n → ∀ F : Finset (Finset ℕ),
    F ⊆ (Finset.range n).powersetCard k →
    (∀ S ⊆ F, S.card = r → ¬ IsSunflowerFamily S) →
    F.card * b ^ k ≤ n.choose k
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:

**1. Match.** The English headline says the same thing as `Result`: for all r and b there is a D such that if n ≥ D·k, every r-sunflower-free family of k-subsets of {0,…,n−1} has |F|·b^k ≤ C(n,k). Edge cases change nothing. When r ≤ 2, `IsSunflowerFamily` holds trivially, so the Hypothesis just bounds |F| by C^k, which is consistent. When b = 0 the statement is trivial. The surrounding text about the unconditional (c·r·log k)^k bound and the log k gap is commentary and does not overclaim. So the English matches.

**2. Why it does not count as resting on the wild part.** The proof has two steps:
- One instantiation of the Hypothesis: a sunflower-free family has |F| ≤ C^k.
- One textbook inequality: C(n,k) ≥ (n/k)^k, which they reprove in Lean as m^k ≤ C(mk,k).

Setting D = bC finishes it. The Result is the conjecture's bound rewritten as a density, which is weaker. It also throws away exactly what makes the conjecture hard, because the conjecture is about families on arbitrarily large ground sets, and the Result only looks at families on n ≥ Dk points. The "Why the hypothesis is needed" section only shows that the Result is not known unconditionally. It does not show that deriving it from the conjecture takes any real work. Any reader of the conjecture would get this in one line, so the hypothesis is used in a trivial, instantiated way. Under the rules that is a NO.

There is also a point against keeping it. In the linear regime, C(Dk,k) is only about (eD)^k, so the Result is itself just a single-exponential bound in k for families with ≤ Dk points. That is the conjecture restricted to ground sets of linear size, a special case written as a density. Not worth keeping.

**3. Novelty.** I did one standard web search and found no source that states this density form explicitly. That is expected, since it is an immediate corollary. Related work:
- Hegedüs gives a bound of 3·C(n, n/3) for 3-petal families on [n] when 3k/2 ≤ n ≤ 3k: https://arxiv.org/pdf/1702.02831
- A 2018 note bounds sunflower-free families whose union has at most k² points: https://arxiv.org/abs/1804.10050v1
- A paper bounds families avoiding a sunflower with a fixed core size by φ(s,t)·C(n,k) when n/k is large compared with log terms (I only saw the abstract-level snippet): https://pdf.arxiv.org/pdf/2410.06156
- A paper noting that Erdős–Szemerédi follows from Erdős–Rado, and that Erdős–Rado is still open even for r = 3: https://arxiv.org/pdf/2010.05992

None of these gives the Result unconditionally, but finding nothing does not make it new in any useful sense.

Sources:
- [arXiv 1702.02831](https://arxiv.org/pdf/1702.02831)
- [arXiv 1804.10050](https://arxiv.org/abs/1804.10050v1)
- [arXiv 2410.06156](https://pdf.arxiv.org/pdf/2410.06156)
- [arXiv 2010.05992](https://arxiv.org/pdf/2010.05992)
