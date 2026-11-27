# Graphs with no polynomial-size homogeneous set are almost tiled by induced copies of any fixed graph

- Hypothesis: #60 Erdos-Hajnal conjecture ([file](../../hypotheses/060-erdos-hajnal-conjecture.md), [Lean](../../formal/H060.lean))
- Date: 2026-11-26
- Status: REJECTED
- Lean: [060-graphs-with-no-polynomial-size-homogeneous-set-are-almost-ti-try2.lean](060-graphs-with-no-polynomial-size-homogeneous-set-are-almost-ti-try2.lean)

## Result

Fix a graph H on k ≥ 1 vertices. Then there is an exponent δ > 0 with the following property. For every η > 0 there is a constant c > 0 such that the next statement holds for every n-vertex graph G whose cliques and independent sets all have fewer than c·n^δ vertices. G contains a family of induced copies of H whose vertex sets are pairwise disjoint, and these copies together cover at least (1 − η)·n vertices.

So a graph with only small homogeneous sets does more than contain H somewhere. Its vertex set can be almost perfectly split into vertex-disjoint induced copies of H, with fewer than η·n vertices left over. The exponent δ does not depend on η.

## How it follows from the hypothesis

1. Apply the hypothesis to H. This gives δ > 0 and c₀ > 0 such that every H-free graph on m vertices has a homogeneous set of size at least c₀·m^δ. For a given η, set c = c₀·η^δ.
2. **Finding one copy inside a large set (`find_copy`).** Let G be as in Result and let U be any vertex set with |U| ≥ η·n. Relabel U as Fin |U| and pull G back along that relabelling to get a graph G' on |U| vertices.
   - Suppose G' had no induced H. Step 1 gives a homogeneous set of G' of size at least c₀·|U|^δ.
   - Its image in G is homogeneous and has the same size. That size is at least c₀·(η·n)^δ = c·n^δ, which contradicts the assumption on G.
   - So G' contains an induced H. Composing with the pullback embedding gives an induced copy of H in G that lies entirely inside U.
3. **Greedy packing (`greedy`).** This is an induction on an upper bound for |U|. If |U| < η·n, take the empty family. Otherwise:
   - Step 2 gives a copy e of H inside U. Delete its k vertices from U, which leaves fewer vertices.
   - Apply the induction hypothesis to the smaller set. This gives a pairwise disjoint family P of copies inside U minus the range of e, with |U| − k < η·n + k·|P|.
   - Add e to P. The new family is still pairwise disjoint, because the copies in P avoid the range of e. Also e ∉ P, since its range is nonempty. Hence |U| < η·n + k·(|P| + 1).
4. **Conclusion (`main`).** Run step 3 with U equal to the whole vertex set. This gives n < η·n + k·|P|, so (1 − η)·n ≤ k·|P|. The copies are disjoint and each has k vertices, so they cover at least (1 − η)·n vertices.

## Why the hypothesis is needed

Take η = 1/2 in Result. Any graph with at least one vertex whose homogeneous sets are all smaller than c·n^δ must then contain at least one induced copy of H. Equivalently, every H-free n-vertex graph has a homogeneous set of size at least c·n^δ. That is the Erdős–Hajnal conjecture for H, which is open for most H. The best unconditional bounds for general H are of order exp(c·√(log n)), far below any power of n. So Result cannot be proved without settling the conjecture.

The proof also needs more than the bare existence of one copy. The hypothesis is used again at every round of the greedy procedure, each time on an induced subgraph of a different size. The choice c = c₀·η^δ is what keeps the polynomial bound valid all the way down to η·n remaining vertices.

```lean
/-- Polynomial Ramsey graphs are almost tiled by induced copies of any fixed graph:
for each `H` on `k ≥ 1` vertices there is `δ > 0` such that for every `η > 0` some
`c > 0` works: every `n`-vertex graph whose homogeneous sets all have fewer than
`c * n ^ δ` vertices has a family of pairwise vertex-disjoint induced copies of `H`
covering at least `(1 - η) * n` vertices. -/
def Result : Prop :=
  ∀ (k : ℕ) (H : SimpleGraph (Fin k)), 0 < k →
    ∃ δ : ℝ, 0 < δ ∧ ∀ η : ℝ, 0 < η → ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        (∀ s : Finset (Fin n), IsHomogeneous G s → (s.card : ℝ) < c * (n : ℝ) ^ δ) →
        ∃ P : Finset (H ↪g G),
          (P : Set (H ↪g G)).PairwiseDisjoint (fun e => Set.range ⇑e) ∧
          (1 - η) * (n : ℝ) ≤ (k : ℝ) * (P.card : ℝ)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **MATCH.** The English statement matches the Lean `Result`. Both have k ≥ 1, δ chosen before η, and c depending on η. The hypothesis on G is that every homogeneous set is smaller than c·n^δ. The conclusion is a pairwise vertex-disjoint family P of induced embeddings with (1−η)n ≤ k·|P|. Each embedding is injective and the copies are disjoint, so k·|P| is exactly the number of covered vertices, and "cover at least (1−η)n vertices" says the same thing. The English adds nothing beyond this.
- **FROM_WILD: NO.** `Result` is just the hypothesis restated. The write-up shows this itself: setting η = 1/2 in `Result` gives back Erdős–Hajnal for H, with the same δ and a changed constant. Going the other way takes only a routine greedy argument. The hypothesis is inherited by induced subgraphs, so it applies to whatever vertices are still uncovered while at least ηn remain. Taking c = c₀·η^δ keeps the bound polynomial all the way down. So `Result` is logically equivalent to the hypothesis, and the extra content (almost-tiling instead of a single copy) comes from a textbook greedy step. The hypothesis is used in full, but only by repeating it. The result adds no new mathematical content and does not move the conjecture forward. This is a disguised special case or equivalent form, so the answer is NO.
- **NOVELTY.** One search ("Erdős–Hajnal conjecture equivalent vertex-disjoint induced copies of H cover almost all vertices greedy") found no paper stating this exact packing form. The nearest hits are Rödl/Nikiforov-type theorems and their polynomial versions, which are known to imply Erdős–Hajnal, and Fox–Sudakov "cover almost all vertices" density results. The packing form is the kind of remark experts would treat as folklore, so not finding it written down does not make it worth keeping.
- **Verdict:** Not worth keeping.

Sources:
- [A further extension of Rödl's theorem](https://ar5iv.labs.arxiv.org/html/2208.07483)
- [Equivalence between Erdős-Hajnal and polynomial Rödl and Nikiforov conjectures](https://arxiv.org/html/2403.08303v2)
- [Fox–Sudakov / density paper (Princeton)](https://web.math.princeton.edu/%7Epds/papers/density1/paper.pdf)
- [The Erdős-Hajnal Conjecture ,  A Survey (Chudnovsky)](https://arxiv.org/pdf/1606.08827)
- [Erdős–Hajnal conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Erd%C5%91s%E2%80%93Hajnal_conjecture)
