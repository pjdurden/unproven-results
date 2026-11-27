# Graphs with only small homogeneous sets contain every k-vertex graph as an induced subgraph

- Hypothesis: #60 Erdos-Hajnal conjecture ([file](../../hypotheses/060-erdos-hajnal-conjecture.md), [Lean](../../formal/H060.lean))
- Date: 2026-11-26
- Status: REJECTED
- Lean: [060-graphs-with-only-small-homogeneous-sets-contain-every-k-vert-try1.lean](060-graphs-with-only-small-homogeneous-sets-contain-every-k-vert-try1.lean)

## Result
For every k there are constants δ > 0 and c > 0 that work for all k-vertex graphs at once. Let G be any graph on n vertices in which every clique and every independent set has fewer than c·n^δ vertices. Then every graph on k vertices appears in G as an induced subgraph. So graphs that are "Ramsey-like" in the polynomial sense contain all 2^(k choose 2) labelled k-vertex patterns, and one exponent covers all of them.

## How it follows from the hypothesis
1. Fix k. For each graph H on `Fin k`, the hypothesis gives an exponent δ(H) > 0 and a constant c(H) > 0. Choice turns these into functions δ, c from `SimpleGraph (Fin k)` to ℝ.
2. There are only finitely many graphs on `Fin k`, because a graph is fixed by its adjacency relation, which lies in the finite type `Fin k → Fin k → Prop`. So δ has a minimiser H₀ and c has a minimiser H₁. Set δ = δ(H₀) > 0 and c = c(H₁) > 0.
3. Let G on n vertices have all homogeneous sets smaller than c·n^δ. Taking the empty set (which is a clique) gives 0 < c·n^δ. This rules out n = 0, because then 0^δ = 0. So n ≥ 1.
4. Suppose some H on k vertices does not embed in G as an induced subgraph. Then G is H-free, and the hypothesis gives a homogeneous set s with c(H)·n^δ(H) ≤ |s|.
5. Since n ≥ 1 and δ ≤ δ(H), we have n^δ ≤ n^δ(H). Together with c ≤ c(H), this gives c·n^δ ≤ c(H)·n^δ(H) ≤ |s|. That contradicts the assumption that |s| < c·n^δ. Hence every k-vertex graph embeds as an induced subgraph.
6. The converse also holds. Given H on k vertices, use the uniform constants. If an H-free graph had no homogeneous set of size at least c·n^δ, the Result would embed H in it, which is impossible.

## Why the hypothesis is needed
The Result is equivalent to the hypothesis: `main` proves one direction and `reverse` the other. A proof of the Result without the hypothesis would therefore settle the Erdős–Hajnal conjecture for every H. The unconditional tools (Ramsey's theorem and the Erdős–Hajnal bound of the form 2^(c·√log n)) only give homogeneous sets of subpolynomial size. They cannot force every k-vertex pattern to appear in a graph whose homogeneous sets are merely smaller than a fixed power of n. The step that adds content over a single application of the conjecture is step 2: taking a minimum over the finitely many patterns gives one exponent for all of them.

```lean
/-- Polynomial Ramsey graphs are universal: one exponent `δ` and constant `c`
for each `k` such that any graph on `n` vertices with all cliques and independent
sets smaller than `c * n ^ δ` contains every `k`-vertex graph as an induced subgraph. -/
def Result : Prop :=
  ∀ (k : ℕ), ∃ δ : ℝ, 0 < δ ∧ ∃ c : ℝ, 0 < c ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      (∀ s : Finset (Fin n), IsHomogeneous G s → (s.card : ℝ) < c * (n : ℝ) ^ δ) →
        ∀ H : SimpleGraph (Fin k), Nonempty (H ↪g G)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match:** The English matches Result. For each k there is one exponent δ > 0 and one constant c > 0. Every n-vertex graph whose homogeneous sets all have fewer than c·n^δ vertices then contains every graph on `Fin k` as an induced subgraph. The extra remarks (all 2^(k choose 2) labelled patterns, and that n = 0 is ruled out) are accurate and add nothing to the claim.
- **From wild:** Result is a restatement of the hypothesis. The write-up says so itself: `main` and `reverse` prove the two are equivalent. The only work is taking the contrapositive and then the minimum of δ and c over the finitely many graphs on `Fin k`. That is routine bookkeeping. The hypothesis is not used to reach new mathematics. Result is just the Erdős–Hajnal conjecture in its "Ramsey graphs are universal" form, so it says nothing beyond the hypothesis.
- **Novelty:** This exact form is in the literature. Linial and Morgenstern state it as their Conjecture 1.2: for every k there is ε > 0 such that any n-vertex graph G with α(G), ω(G) < n^ε is k-universal. They call it a known equivalent of Erdős–Hajnal and cite Alon–Pach–Solymosi. The Erdős–Hajnal survey treats it as standard too. The uniform-over-H step is a folklore remark.
- **Verdict:** Discard. It is a known equivalent reformulation, not a consequence.
- **Searches:** "Erdős–Hajnal conjecture equivalent formulation graphs without homogeneous set of size n^epsilon contain every k-vertex graph induced universal".

Sources:
- [Linial–Morgenstern, "Graphs with few 3-cliques and 3-anticliques are 3-universal" (arXiv:1306.2020)](https://arxiv.org/pdf/1306.2020)
- [Alon–Pach–Solymosi, "Ramsey-type theorems with forbidden subgraphs"](https://web.math.princeton.edu/~nalon/PDFS/aps4.pdf)
- [Chudnovsky, "The Erdős–Hajnal Conjecture ,  A Survey" (arXiv:1606.08827)](https://arxiv.org/pdf/1606.08827)
- [Wikipedia: Erdős–Hajnal conjecture](https://en.wikipedia.org/wiki/Erd%C5%91s%E2%80%93Hajnal_conjecture)
