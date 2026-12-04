# Graphs without polynomial homogeneous sets contain every k-vertex graph as an induced subgraph

- Hypothesis: #60 Erdos-Hajnal conjecture ([file](../../hypotheses/060-erdos-hajnal-conjecture.md), [Lean](../../formal/H060.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [060-graphs-without-polynomial-homogeneous-sets-contain-every-k-v-try1.lean](060-graphs-without-polynomial-homogeneous-sets-contain-every-k-v-try1.lean)

## Result
For every k there are constants δ > 0 and c > 0 with the following property. Let G be any graph on n vertices in which every clique and every independent set has fewer than c·n^δ vertices. Then G contains **every** graph on k vertices as an induced subgraph.

Put another way, a graph that is "polynomially Ramsey" (it has no polynomial-size homogeneous set) is induced-universal for all graphs of a fixed size. The thresholds δ and c depend only on k, and the same pair works for all 2^(k choose 2) graphs H on k vertices at once.

## How it follows from the hypothesis
1. Fix k. Apply the hypothesis to each graph H on vertex set Fin k. Using choice, this gives functions δ(H) > 0 and c(H) > 0 such that every H-free graph G on n vertices has a homogeneous set of size at least c(H)·n^δ(H).
2. There are only finitely many graphs on Fin k. A graph is determined by its adjacency relation, which lives in the finite type Fin k → Fin k → Prop. So δ attains a minimum at some H₁, and c attains a minimum at some H₂. Set δ₀ = δ(H₁) > 0 and c₀ = c(H₂) > 0.
3. Take any n, any G on Fin n with all homogeneous sets smaller than c₀·n^δ₀, and any H on Fin k. Suppose H has no induced embedding into G. Then G is H-free, so step 1 gives a homogeneous set s with c(H)·n^δ(H) ≤ |s|.
4. Compare the bounds: c₀·n^δ₀ ≤ c(H)·n^δ(H).
   - If n = 0, both sides are 0 because the exponents are positive.
   - If n ≥ 1, then n^δ₀ ≤ n^δ(H) because δ₀ ≤ δ(H) and the base is at least 1. Also c₀ ≤ c(H), and all factors are nonnegative.
5. Steps 3 and 4 give |s| < c₀·n^δ₀ ≤ c(H)·n^δ(H) ≤ |s|, a contradiction. So H embeds into G as an induced subgraph.

The converse also holds (proved below as `reverse`): if G is H-free and had no large homogeneous set, the Result would force an induced copy of H into G.

## Why the hypothesis is needed
Without the hypothesis, all we know about graphs lacking homogeneous sets of size n^δ comes from Ramsey's theorem, and that only gives logarithmic-size homogeneous sets. Nothing known forces such a graph to contain, for example, an induced 5-cycle together with every other 5-vertex graph at once, at a polynomial threshold that is the same for every n. The Result actually implies the full conjecture (see `reverse`), so proving it without the hypothesis would settle an open problem.

```lean
/-- Every graph on `n` vertices whose cliques and independent sets all have fewer
than `c * n ^ δ` vertices contains every `k`-vertex graph as an induced subgraph. -/
def Result : Prop :=
  ∀ k : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∃ c : ℝ, 0 < c ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      (∀ s : Finset (Fin n), IsHomogeneous G s → (s.card : ℝ) < c * (n : ℝ) ^ δ) →
        ∀ H : SimpleGraph (Fin k), Nonempty (H ↪g G)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: **MATCH.** The English says what `Result` says. For each k there is one pair δ > 0, c > 0 that works for all graphs H on Fin k at once. If every homogeneous set in G is smaller than c·n^δ, then every such H embeds in G as an induced subgraph. The English doesn't add anything beyond that. The Lean premise isn't vacuous in a way that matters. At n = 0 it fails because the empty set is homogeneous and 0 < c·0^δ is false. For larger n it is non-trivial.

**FROM_WILD.** The answer is NO because `Result` is the hypothesis restated. The write-up admits this: it proves `reverse`, so Result ⇔ Hypothesis. The forward proof is a contrapositive plus taking the minimum of δ and c over the finitely many graphs on Fin k. That is bookkeeping, not mathematics. "A graph with no polynomial homogeneous set contains every H on k vertices" is just "no H-free graph lacks a polynomial homogeneous set", quantified over the finite set of H. The one extra point is that a single δ and c work for all H on k vertices, and taking the minimum over a finite set gives that immediately. It adds no content. The hypothesis is used in full, not in some deeper way. The result is a reformulation, not a consequence.

**NOVELTY.** This is a folklore equivalent form of Erdős–Hajnal. Being universal for all small graphs at a polynomial Ramsey threshold is the standard contrapositive reading, so EH is already stated this way in substance. The literature lists many such reformulations: polynomial-size perfect induced subgraphs, cographs, the polynomial Rödl property, and the tournament version. My search didn't find this exact wording. Still, an immediate contrapositive with a finite minimum doesn't count as new, so I'm marking it KNOWN.

Verdict: **not worth keeping.** It is the conjecture restated, not a consequence of it.

Sources:
- [Erdős–Hajnal conjecture (Wikipedia)](https://Www.Wikipedia.org/wiki/Erd%C5%91s%E2%80%93Hajnal_conjecture)
- [Bucić–Fox–Pham, Equivalence between Erdős–Hajnal and polynomial Rödl and Nikiforov conjectures, arXiv:2403.08303](https://arxiv.org/html/2403.08303v2)
- [arXiv:2606.06258](https://arxiv.org/html/2606.06258v2)
