# Polynomially few cliques and independent sets cover every H-free graph

- Hypothesis: #60 Erdos-Hajnal conjecture ([file](../../hypotheses/060-erdos-hajnal-conjecture.md), [Lean](../../formal/H060.lean))
- Date: 2026-11-30
- Status: REJECTED
- Lean: [060-polynomially-few-cliques-and-independent-sets-cover-every-h-try1.lean](060-polynomially-few-cliques-and-independent-sets-cover-every-h-try1.lean)

## Result
For every finite graph H there are constants ε > 0 and C > 0 such that, for every n, the vertex set of any n-vertex graph with no induced copy of H can be covered by at most C·n^(1−ε) sets, each of which is a clique or an independent set. In other words, the cochromatic number of H-free graphs is O(n^(1−ε)).

For general graphs the best possible bound is about n / log n. A saving by a fixed power of n is not known unconditionally for an arbitrary H. The converse also holds and is proved below, so the Result is equivalent to the hypothesis.

## How it follows from the hypothesis
1. **Normalizing the exponent.** The hypothesis gives δ and c for H. Replace δ by some d with 0 < d < 1 and d ≤ δ. Then c·m^d ≤ c·m^δ for every m (when m = 0 both sides are 0), so the bound still holds with exponent d.
2. **Passing to induced subgraphs** (`restrict`). Take any vertex set S of G and list it as Fin |S| using an embedding f. The pulled-back graph `G.comap f` is still H-free, because an induced copy of H in it would compose with `Embedding.comap f G` to give one in G. Applying the hypothesis to it gives a homogeneous set. Its image under f (`hom_map`) is a homogeneous subset s of S in G with |s| ≥ c·|S|^d.
3. **A concavity inequality** (`key`). Take m > 0, t with c·m^d ≤ t ≤ m, and x = m − t. Weighted AM-GM gives x^(1−d)·m^d ≤ (1−d)x + d·m = m − (1−d)t. It follows that x^(1−d) + c(1−d) ≤ m^(1−d).
4. **Greedy covering** (`cover_aux`). Induct on a bound for |S|. If S is empty, use no sets. Otherwise remove the homogeneous set s from step 2, cover S \ s by induction, and add s to that cover. Step 3 with x = |S \ s|, t = |s| and m = |S| keeps the invariant |P|·c(1−d) ≤ |S|^(1−d).
5. **Conclusion.** Apply step 4 to S = all vertices and take ε = d and C = 1/(c(1−d)).
6. **Converse** (`reverse`). If n ≥ 1 vertices are covered by |P| ≤ C·n^(1−ε) homogeneous sets, the largest set s satisfies n ≤ |P|·|s|. Hence n^ε ≤ C·|s|. When n = 0 the empty set works.

## Why the hypothesis is needed
The only general tool for finding homogeneous sets in H-free graphs is the Ramsey-type bound. It gives sets of size only about log n, or exp(c·√(log n)) by the known partial result for H-free graphs. Removing such sets one at a time needs about n / exp(c·√(log n)) pieces, which is not a power saving. Step 4 gets a cover of size n^(1−ε) only because each removal takes away a polynomially large piece, and that is exactly the content of the hypothesis. The converse in step 6 shows the Result is in fact equivalent to the hypothesis, so proving it outright would settle the Erdős–Hajnal conjecture.

```lean
/-- For every finite graph `H` there are `ε > 0` and `C > 0` such that every `H`-free
graph on `n` vertices has its vertex set covered by at most `C * n ^ (1 - ε)` sets,
each a clique or an independent set. -/
def Result : Prop :=
  ∀ (k : ℕ) (H : SimpleGraph (Fin k)),
    ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), InducedFree H G →
        ∃ P : Finset (Finset (Fin n)), (∀ s ∈ P, IsHomogeneous G s) ∧
          (∀ v : Fin n, ∃ s ∈ P, v ∈ s) ∧ (P.card : ℝ) ≤ C * (n : ℝ) ^ (1 - ε)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **Match.** The English headline says the same thing as the Lean `Result`: for every H there are ε > 0 and C > 0 such that every H-free graph on n vertices is covered by at most C·n^(1−ε) homogeneous sets. "Cochromatic number O(n^(1−ε))" is a correct paraphrase, and nothing extra is claimed. The equivalence is stated in the commentary and appears as a separate lemma (`reverse`); it is not part of `Result` itself. The edge cases are harmless. When k = 0 the empty H embeds into every G, so the statement is vacuous. When n = 0 the empty cover works. The background claims are accurate: about n/log n is the best bound in general, and there is no unconditional power saving for an arbitrary H.
- **From wild: NO, because it is a restatement.** The writeup proves its own converse (step 6). Covering by n^(1−ε) homogeneous sets means the largest set in the cover has size at least n^ε/C, which is exactly the hypothesis. So `Result` is just Erdős–Hajnal written in its cochromatic form. The forward direction is the textbook greedy argument: repeatedly remove a homogeneous set of size c·|S|^δ, which uses about n^(1−δ) pieces. That is the standard way polynomial homogeneous sets turn into polynomial covers, and the hypothesis is used directly, with no new mechanism. Assuming the conjecture and getting back an equivalent form of the conjecture adds nothing.
- **Novelty.** I ran one search: "Erdős–Hajnal conjecture equivalent cochromatic number n^{1-ε} cover by cliques and independent sets H-free". It found no source that states this cochromatic/covering equivalence outright, so the verdict is NOT FOUND. The argument is the routine greedy removal step and reads as folklore. Equivalent formulations that are documented include the large perfect induced subgraph version and Fox's equivalence with α-narrowness. Not worth keeping.

Sources:
- [The Erdős–Hajnal Conjecture ,  A Survey (Chudnovsky), arXiv:1606.08827](https://arxiv.org/pdf/1606.08827)
- [Erdős–Hajnal conjecture ,  Wikipedia](https://en.wikipedia.org/wiki/Erd%C5%91s%E2%80%93Hajnal_conjecture)
- [arXiv:1508.00634](https://arxiv.org/pdf/1508.00634v1)
- [arXiv:2512.09176](https://arxiv.org/pdf/2512.09176)
