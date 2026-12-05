# Graphs with a forbidden induced subgraph can be covered by O(n^(1-ε)) cliques and independent sets

- Hypothesis: #60 Erdos-Hajnal conjecture ([file](../../hypotheses/060-erdos-hajnal-conjecture.md), [Lean](../../formal/H060.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [060-graphs-with-a-forbidden-induced-subgraph-can-be-covered-by-o-try1.lean](060-graphs-with-a-forbidden-induced-subgraph-can-be-covered-by-o-try1.lean)

## Result
For every finite graph H there are constants 0 < ε < 1 and C > 0 such that, for every graph G on n vertices with no induced copy of H, the vertex set of G can be covered by at most C · n^(1-ε) sets, each of which is a clique or an independent set.

Without extra assumptions, the best known bound is about n / log n such sets, which comes from Ramsey's theorem. The Result says that forbidding one induced pattern brings the count down to a fixed power of n below n. It is also equivalent to the hypothesis. If the cover has m ≤ C n^(1-ε) parts, then by pigeonhole one part has at least n/m ≥ n^ε / C vertices. Because of this equivalence, the Result cannot be proved without the hypothesis.

## How it follows from the hypothesis
1. **`inducedFree_comap`.** If G has no induced H, then neither does any graph pulled back along an injective map. An induced H in the pulled-back graph would compose with that map into an induced H in G.
2. **`homog_map`.** If a set is a clique or an independent set in the pulled-back graph, its image is the same kind of set in G. Adjacency is preserved by definition. For non-adjacency, injectivity keeps distinct vertices distinct.
3. **`transfer`.** The hypothesis only talks about graphs on `Fin n`. Using a bijection between V and `Fin n`, steps 1 and 2 carry it over to a graph on any finite type V.
4. **`subset_version`.** Apply step 3 to the subgraph induced on any vertex subset S, through `S.equivFin`. This gives a clique or independent set inside S of size at least c|S|^δ.
5. **Shrinking δ (in `main`).** Replace δ by δ' = min(δ, 1/2), so that 0 < δ' < 1. The bound still holds, since n^δ' ≤ n^δ for n ≥ 1, and both sides are 0 when n = 0.
6. **`key_ineq`.** Let a, b ≥ 0 with a + b > 0, and suppose c(a+b)^δ ≤ b. Then a^(1-δ) + c(1-δ) ≤ (a+b)^(1-δ).
   - Weighted AM-GM gives a^(1-δ)(a+b)^δ ≤ (1-δ)a + δ(a+b).
   - Adding (1-δ) times the hypothesis and dividing by (a+b)^δ gives the inequality.
7. **`greedy_cover`, by induction on |S|.** Take a clique or independent set s ⊆ S with |s| ≥ c|S|^δ. It is nonempty when S is. Cover S \ s by induction and add s to the cover. Step 6, with a = |S \ s| and b = |s|, shows the invariant (number of sets) · c(1-δ) ≤ |S|^(1-δ) still holds. The empty case is handled by `empty_cover`.
8. **Conclusion (in `main`).** Take S to be all n vertices. Dividing by c(1-δ') gives at most C · n^(1-ε) sets, with ε = δ' and C = 1/(c(1-δ')).

## Why the hypothesis is needed
As noted above, the Result implies the hypothesis by pigeonhole. A cover by C n^(1-ε) cliques and independent sets always contains one of size at least n^ε / C. So proving the Result outright would settle the Erdős–Hajnal conjecture, which is open. What is known unconditionally only gives covers of size roughly n / log n, which is not of the form n^(1-ε).

```lean
/-- Every graph with no induced copy of `H` has its vertices covered by
`O(n^(1-ε))` sets, each a clique or an independent set. -/
def Result : Prop :=
  ∀ (k : ℕ) (H : SimpleGraph (Fin k)),
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), InducedFree H G →
        ∃ F : Finset (Finset (Fin n)), (F.card : ℝ) ≤ C * (n : ℝ) ^ (1 - ε) ∧
          (∀ t ∈ F, IsHomogeneous G t) ∧ ∀ v : Fin n, ∃ t ∈ F, v ∈ t
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English claim says exactly what `Result` says: for each H there are 0 < ε < 1 and C > 0, and every H-free G on n vertices can be covered by at most C·n^(1−ε) sets, each a clique or an independent set. The n = 0 case is fine, because the empty family works. The background text has one error, though it is not part of the claim. It says "the best known bound is about n/log n, from Ramsey's theorem." That is wrong for H-free graphs. Erdős–Hajnal (1989) already give homogeneous sets of size e^{c√log n}, and the same greedy argument then gives covers of size about n/e^{c√log n}. So the motivation is stated badly, but the formal claim matches.
- **FROM_WILD.** The write-up admits that Result is equivalent to the hypothesis. One direction is pigeonhole. The other is the standard greedy argument: repeatedly remove a homogeneous set of size c·|S|^δ, which gives O(n^{1−δ}) parts. So Result is the Erdős–Hajnal conjecture in a different form. It is a restatement, not a consequence that needs the "wild" content in any new way. The proof just shrinks δ to below 1/2, applies the hypothesis to every induced subgraph, and runs the greedy induction. That is routine bookkeeping. The criterion says to answer NO for a restatement, and it is one.
- **NOVELTY.** In my search, no source stated this exact equivalence in so many words. As far as I know, though, the step from "polynomial homogeneous sets in every H-free graph" to "cover by n^{1−ε} homogeneous sets" is standard folklore in Erdős–Hajnal and Ramsey-type work. Removing homogeneous sets one by one is the usual way to turn a Ramsey bound into a cover or colouring bound. A related statement is already on the Wikipedia page: H-free graphs contain a perfect induced subgraph of polynomial size. The search was "Erdős–Hajnal conjecture equivalent partition vertex set into n^{1-ε} cliques and independent sets." It found related surveys but not a verbatim statement. I am marking it KNOWN because it is an immediate, well-known reformulation, not a new result.
- **Verdict:** not worth keeping. It is a tautological reformulation of the hypothesis, and its motivating text contains a false claim about the known unconditional bound.

Sources:
- [Erdős–Hajnal conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Erd%C5%91s%E2%80%93Hajnal_conjecture)
- [Chudnovsky–Scott–Seymour, Erdős–Hajnal paper (Oxford)](https://people.maths.ox.ac.uk/~scott/Papers/erdoshajnal.pdf)
- [Recent developments in graph Ramsey theory (Conlon–Fox–Sudakov)](https://arxiv.org/pdf/1501.02474)
- [Erdős–Hajnal-type theorems in hypergraphs](https://arxiv.org/pdf/1104.5544)
- [Loebl notes (CUNI)](https://kam.mff.cuni.cz/~loebl/clanky/brucefinn.pdf)
