# Graphs with only small homogeneous sets contain linearly many vertex-disjoint induced copies of H

- Hypothesis: #60 Erdos-Hajnal conjecture ([file](../../hypotheses/060-erdos-hajnal-conjecture.md), [Lean](../../formal/H060.lean))
- Date: 2026-12-02
- Status: REJECTED
- Lean: [060-graphs-with-only-small-homogeneous-sets-contain-linearly-man-try2.lean](060-graphs-with-only-small-homogeneous-sets-contain-linearly-man-try2.lean)

## Result
Fix a finite graph H on k vertices. There are constants δ > 0 and c > 0 with this property. Let G be any graph on n vertices in which every clique and every independent set has fewer than c·n^δ vertices. Then G contains m pairwise vertex-disjoint induced copies of H for every m with 2km ≤ n. So G has about n/(2k) disjoint induced copies of H, which is a linear number. The hypothesis by itself only gives one copy.

## How it follows from the hypothesis
1. **Robustness lemma.** Take δ and c for H from the hypothesis, and set c' = c / 2^δ. Suppose every homogeneous set of G has fewer than c'·n^δ vertices, and S is a vertex set with |S| ≥ n/2. Then G[S] contains an induced copy of H.
   - Index S as Fin |S| using an embedding e : Fin |S| ↪ Fin n with values in S.
   - Suppose the pulled-back graph G.comap e has no induced H. Then the hypothesis gives a homogeneous set t in it with c·|S|^δ ≤ |t|.
   - Mapping t forward by e gives a homogeneous set of G of the same size (lemma `homog_map`).
   - Since n/2 ≤ |S|, rpow monotonicity gives c'·n^δ = c·(n/2)^δ ≤ c·|S|^δ ≤ |t| < c'·n^δ. That is a contradiction.
   - So the induced copy exists, and composing it with e places it inside S.
2. **Greedy induction on m.** Suppose we already have m disjoint copies, encoded as an injective map g : Fin m × Fin k → Fin n, with 2k(m+1) ≤ n.
   - The used vertices number at most mk ≤ n/2, so their complement S has |S| ≥ n/2.
   - Step 1 gives a new induced copy f of H inside S.
3. **Gluing.** Extend g to Fin (m+1) × Fin k, using f on the last index.
   - Injectivity holds because f avoids the image of g, f is injective, and g is injective.
   - The induced-adjacency condition holds row by row.

## Why the hypothesis is needed
- Without the Erdős–Hajnal property for H, nothing forces even one induced copy of H into a graph whose homogeneous sets are all smaller than a power of n. The best unconditional bounds only rule out homogeneous sets of size roughly e^{√log n}.
- The hypothesis supplies the polynomial bound, and the argument needs that bound in a specific way: it must survive passing to any half of the vertex set, at a cost of only a factor 2^δ in the constant. Repeating that step is what turns one copy into linearly many disjoint ones.

```lean
/-- For each `H` there are `δ, c > 0` such that every `n`-vertex graph whose
homogeneous sets all have fewer than `c * n ^ δ` vertices contains `m` pairwise
vertex-disjoint induced copies of `H` whenever `2 * k * m ≤ n`.
Copy `i` is `fun a => g (i, a)`; injectivity of `g` means the copies are disjoint. -/
def Result : Prop :=
  ∀ (k : ℕ) (H : SimpleGraph (Fin k)), ∃ δ : ℝ, 0 < δ ∧ ∃ c : ℝ, 0 < c ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      (∀ s : Finset (Fin n), IsHomogeneous G s → (s.card : ℝ) < c * (n : ℝ) ^ δ) →
        ∀ m : ℕ, 2 * k * m ≤ n →
          ∃ g : Fin m × Fin k → Fin n, Function.Injective g ∧
            ∀ (i : Fin m) (a b : Fin k), G.Adj (g (i, a)) (g (i, b)) ↔ H.Adj a b
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:

**Verdict: not worth keeping.** The Lean result is just the Erdős–Hajnal conjecture stated as its contrapositive, plus a routine greedy argument.

- **MATCH.** The English matches the Lean `Result`: the same quantifiers, the same constants δ and c, the bound 2km ≤ n, and an injective map g giving vertex-disjoint induced copies. The edge cases are harmless. When n = 0, the empty set is homogeneous and c·0^δ = 0, so the condition "every homogeneous set is smaller than c·n^δ" is false and the statement holds vacuously. When k = 0 it is trivial. One quibble: "the hypothesis by itself only gives one copy" is loose wording, but it is not part of the formal claim. "About n/(2k)" is the honest reading of the bound.

- **FROM_WILD.** Lean needs the conjecture to prove `Result`, but the conjecture is not doing new work. `Result` and the hypothesis are equivalent:
  - **Result gives back the hypothesis.** Take m = 1. Any graph with n ≥ 2k vertices and only small homogeneous sets then contains an induced H, which is the contrapositive of the conjecture. For n < 2k, shrink c so that c·n^δ ≤ 1 there; the empty set is always homogeneous, so the conclusion holds.
  - **The hypothesis gives Result.** Removing the used vertices leaves at least n/2 vertices, which costs only a factor 2^δ in the constant. Then you pick copies greedily. Any condition that survives passing to induced subgraphs and scales polynomially amplifies to linearly many disjoint copies this way, so the argument says nothing specific about Erdős–Hajnal.

  So this is a restatement with a cosmetic packing upgrade. It falls under the "restatement / special case / trivial use" exclusion.

- **The upgrade is weaker than known results.** The Erdős–Hajnal conjecture is already proved equivalent to polynomial Rödl-type and counting versions (Bucić–Fox–Pham, arXiv 2403.08303). Those versions control the density or number of induced copies of H, which is stronger than a disjoint packing found greedily. The "how it follows" section even says the key step is halving the vertex set, which is the standard robustness of polynomial bounds.

- **Search.** I ran one web search for an Erdős–Hajnal formulation in which graphs with no polynomial homogeneous set contain many induced copies of H. I did not find this exact disjoint-copies statement written down, so the label is NOT FOUND. Its proof is a standard greedy argument, so I would treat it as folklore rather than new.

Sources:
- [Equivalence between Erdős-Hajnal and polynomial Rödl and Nikiforov conjectures (arXiv 2403.08303)](https://arxiv.org/html/2403.08303v2)
- [arXiv 2606.06258](https://arxiv.org/html/2606.06258v2)
- [Erdős–Hajnal conjecture, Wikipedia](https://en.wikipedia.org/wiki/Erd%C5%91s%E2%80%93Hajnal_conjecture)
- [Alon–Pach–Solymosi](https://web.math.princeton.edu/~nalon/PDFS/aps4.pdf)
