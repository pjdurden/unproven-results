# Graphs whose homogeneous sets are all small contain every k-vertex graph as an induced subgraph

- Hypothesis: #60 Erdos-Hajnal conjecture ([file](../../hypotheses/060-erdos-hajnal-conjecture.md), [Lean](../../formal/H060.lean))
- Date: 2026-12-02
- Status: REJECTED
- Lean: [060-graphs-whose-homogeneous-sets-are-all-small-contain-every-k-try1.lean](060-graphs-whose-homogeneous-sets-are-all-small-contain-every-k-try1.lean)

## Result
For each k there are constants δ > 0 and c > 0 that work for every graph on k vertices at once. Let G be any graph on n vertices in which every clique and every independent set has fewer than c·n^δ vertices. Then G contains every graph on k vertices as an induced subgraph.

So a graph with only polynomially small homogeneous sets, at a fixed exponent δ that depends only on k, must be induced-universal for all graphs of order k.

## How it follows from the hypothesis
1. Fix k. For each graph H on `Fin k`, the hypothesis gives constants δ_H > 0 and c_H > 0. Use `choose` to turn these into functions δ and c on `SimpleGraph (Fin k)`.
2. There are only finitely many graphs on `Fin k`: the map G ↦ G.Adj into `Fin k → Fin k → Prop` is injective. Pick H₁ with the smallest δ and H₂ with the smallest c. Set δ := δ_{H₁} > 0 and c := c_{H₂} > 0.
3. For every H and n, c·n^δ ≤ c_H·n^{δ_H}. When n = 0, both sides are 0 because the exponents are positive. When n ≥ 1, n^δ ≤ n^{δ_H} because the exponent is smaller and the base is at least 1, and c ≤ c_H.
4. Suppose G has all homogeneous sets smaller than c·n^δ but some H on k vertices does not embed. Then G is H-free. The hypothesis gives a homogeneous set of size at least c_H·n^{δ_H}, which is at least c·n^δ by step 3. That contradicts the assumption.
5. The converse also holds (`reverse`). Apply the Result to an H-free G: since H does not embed, some homogeneous set must reach size c·n^δ.

## Why the hypothesis is needed
Without the hypothesis, the best known guarantee for an arbitrary graph is a homogeneous set of logarithmic size. Nothing known rules out a graph that has only small homogeneous sets but still misses some fixed graph H, so the Result cannot be obtained unconditionally. In fact, `reverse` shows the Result implies the Erdős–Hajnal hypothesis. So the Result is exactly as strong as the conjecture: any proof of it would also prove Erdős–Hajnal, which is open.

```lean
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
NOTES:
- **Match.** The English says the same thing as `Result`: for each k, one δ > 0 and one c > 0 work for all graphs on `Fin k`. Any G whose homogeneous sets are all smaller than c·n^δ then contains every k-vertex H as an induced subgraph. It claims nothing more. The edge case n = 0 is vacuous: the empty set is homogeneous, and 0 < c·0^δ = 0 is false, so no G with n = 0 meets the assumption. That does not change the meaning.
- **From the wild part: no.** `Result` is just the Erdős–Hajnal statement turned around (its contrapositive). The only extra step is taking the smallest δ and c over the finitely many graphs on `Fin k`. The write-up's own `reverse` proves `Result` implies the hypothesis, so the two are equivalent. This is a restatement, not a consequence. It does depend on the open conjecture, but only by restating it, which the criteria count as NO.
- **Novelty.** I ran one web search for this exact wording and did not find it word for word. The hits were other known equivalent forms: the standard form, the version for families of forbidden graphs, polynomial Rödl and the tournament version. I'm still marking it KNOWN because "Erdős–Hajnal fails exactly when there are graphs with only polynomially small homogeneous sets that still miss some fixed H" is a direct restatement of the conjecture. That is my judgement, not something I found in print. Making the constants the same for every H on k vertices is a standard step, since there are only finitely many such graphs. It adds nothing.
- **Verdict.** Not worth keeping. It is the conjecture itself, rephrased.

Sources:
- [Equivalence between Erdős–Hajnal and polynomial Rödl and Nikiforov conjectures (arXiv:2403.08303)](https://arxiv.org/html/2403.08303v2)
- [arXiv:2606.06258](https://arxiv.org/html/2606.06258v2)
- [Erdős–Hajnal conjecture, Wikipedia](https://Www.Wikipedia.org/wiki/Erd%C5%91s%E2%80%93Hajnal_conjecture)
- [Tournaments and the Erdős–Hajnal Conjecture (arXiv:2010.12330)](https://arxiv.org/pdf/2010.12330)
- [Alon–Pach–Solymosi](https://web.math.princeton.edu/~nalon/PDFS/aps4.pdf)
- [Nguyen, Erdős–Hajnal notes](https://people.maths.ox.ac.uk/nguyent/ehnotes.pdf)
