# A graph that vertex deletion cannot tell from its complement has a symmetry fixing at most one vertex

- Hypothesis: #61 Reconstruction conjecture ([file](../../hypotheses/061-reconstruction-conjecture.md), [Lean](../../formal/H061.lean))
- Date: 2026-12-15
- Status: REJECTED
- Lean: [061-a-graph-that-vertex-deletion-cannot-tell-from-its-complement-try2.lean](061-a-graph-that-vertex-deletion-cannot-tell-from-its-complement-try2.lean)

## Result
Take two graphs on n ≥ 2 vertices and compare them as follows. Pair up their vertices by some bijection, delete each matched pair, and compare the resulting smaller graphs in the same way, choosing new bijections each time. Stop when two vertices remain, and then only ask whether those two vertices are joined. Call the graphs *deletion-alike* if the bijections can be chosen so that every final answer agrees. No isomorphism between graphs is ever tested.

**Result.** Let G be a finite graph on n ≥ 2 vertices that is deletion-alike to its own complement. Then G has an automorphism α such that, for every odd m, the power α^m fixes at most one vertex.

Taking m = 1, α moves every vertex except possibly one, so G is not asymmetric. Taking all odd m, every cycle of α has even length, except possibly a single fixed vertex.

Examples are the path on 4 vertices, where α is the reversal, and the 5-cycle, where α is a reflection.

## How it follows from the hypothesis
1. **Two vertices.** Two graphs on 2 vertices that agree on whether an edge exists are isomorphic (`adj_of_two` and the base case of `alike_iso`).
2. **Climbing up.** Suppose deletion-alike graphs on k+2 vertices are always isomorphic. If G and H on k+3 vertices are deletion-alike, some bijection σ makes G - v and H - σ(v) deletion-alike for every v, so these cards are isomorphic. Then G and H are hypomorphic on at least 3 vertices, and the hypothesis gives G ≅ H. Induction covers all sizes (`alike_iso`), using the hypothesis at every order from 3 to n.
3. **Apply to the complement.** This gives an isomorphism from G to its complement, that is, a permutation f of V that exchanges edges and non-edges (`Anti`).
4. **Square it.** Set α = f∘f. Exchanging twice restores adjacency, so α is an automorphism of G.
5. **Odd powers still exchange.** For odd m, g = f^m also exchanges edges and non-edges (`anti_iter`), and α^m = g∘g (`iter_sq`).
6. **A vertex fixed by g∘g is fixed by g.** If g(g(u)) = u but g(u) ≠ u, then g maps the pair {u, g(u)} to itself while exchanging adjacency, which is impossible.
7. **At most one fixed vertex.** If g fixed two different vertices u and v, it would map the pair {u, v} to itself while exchanging adjacency, which is again impossible. So α^m has at most one fixed vertex (`fixed_unique`).

## Why the hypothesis is needed
The assumption on G only compares yes/no answers about pairs of vertices, reached through bijections that are chosen independently at each stage and need not fit together. The conclusion is a single global permutation of V that preserves G. The hypothesis is what joins the local matchings into one map, and it is used at every order from 3 to n.

Without it, there could be a graph that is deletion-alike to its complement but not isomorphic to it. Following the deletions down from such a graph would reach a hypomorphic pair that is not isomorphic, which is a counterexample to the reconstruction conjecture. Steps 4 to 7 would then have no permutation f to start from.

Counting does not replace this. Comparing edge numbers of G and its complement restricts n modulo 4, but it produces no automorphism.

```lean
/-- `Alike k V W G H` compares two graphs by `k` rounds of vertex deletion.
With no rounds left, we only compare whether each graph has an edge.
With `k + 1` rounds left, some bijection `σ` must make `G - v` and `H - σ v`
alike for `k` rounds, for every vertex `v`. The bijections used in later rounds
may depend on all earlier deletions and need not be related to each other.
For graphs on `k + 2` vertices the comparison ends at graphs on two vertices. -/
def Alike : ℕ → (V W : Type) → SimpleGraph V → SimpleGraph W → Prop
  | 0, _, _, G, H => (∃ a b, G.Adj a b) ↔ (∃ a b, H.Adj a b)
  | k + 1, V, W, G, H => ∃ σ : V ≃ W, ∀ v : V,
      Alike k ↥({v}ᶜ : Set V) ↥({σ v}ᶜ : Set W)
        (G.induce ({v}ᶜ : Set V)) (H.induce ({σ v}ᶜ : Set W))

/-- If a graph on `k + 2` vertices cannot be told from its complement by deleting
vertices down to two, then it has an automorphism all of whose odd powers fix
at most one vertex. -/
def Result : Prop :=
  ∀ (k : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V),
    Fintype.card V = k + 2 →
    Alike k V V G Gᶜ →
    ∃ α : G ≃g G, ∀ m : ℕ, Odd m →
      ∀ u v : V, (⇑α)^[m] u = u → (⇑α)^[m] v = v → u = v
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:

**Match**
- `Alike` is the recursive comparison described in English. A fresh bijection is chosen after each deletion, and the only final test is whether an edge exists on two vertices.
- `Fintype.card V = k + 2` is n ≥ 2, and the second graph is `Gᶜ`.
- The conclusion gives one α whose odd powers all fix at most one vertex.
- The "not asymmetric" and "even cycles except one possible fixed vertex" remarks follow directly. An odd cycle of length m would give m fixed points of α^m, so m = 1.
- The P4 and C5 examples are correct.

**From the wild part: why NO**
- **Not a known theorem.** I know of no unconditional proof. Passing from deletion-alike to isomorphic does use reconstruction, at every order from 3 to n. The objection is that the result adds nothing beyond a special case of the conjecture.
- **The assumption is the conjecture in recursive form.** The statement "deletion-alike graphs are isomorphic, at all orders" is equivalent to the reconstruction conjecture:
  - The conjecture gives it by a routine induction.
  - Conversely, hypomorphic graphs on at least 3 vertices have isomorphic cards. Isomorphic cards are deletion-alike, so the graphs are deletion-alike and hence isomorphic.
- **The result uses one instance of this.** It sets H = Gᶜ, which gives "G is self-complementary". This is the only place the hypothesis enters.
- **The rest is classical and unconditional.** Steps 4–7 are the Sachs/Ringel facts on self-complementary graphs. An antimorphism fixes at most one vertex, and its other cycles have length divisible by 4. Its square is therefore an automorphism with even cycles and at most one fixed point.
- **The conclusion is weaker than the special case.** "G is isomorphic to its complement" already implies the stated automorphism. The result is therefore a weakened corollary of the conjecture restricted to pairs (G, Gᶜ), joined to a textbook lemma.
- **The "Why the hypothesis is needed" section does not change this.** It only says that a failure of the first step would be a counterexample to the conjecture. It does not show that the automorphism conclusion itself needs the conjecture.

**Novelty**
- I ran four searches:
  - graphs hypomorphic to their complement, and reconstruction of self-complementary graphs
  - antimorphism cycle structure (Sachs, Ringel)
  - iterated vertex deletion or decks of decks
  - hypomorphy up to complementation
- I did not find the exact combined statement. I worked from search summaries and did not read the papers in full, so this is not proof of novelty.
- The ingredients and close neighbours are known:
  - Antimorphism cycle structure and the at-most-one-fixed-vertex fact: https://en.wikipedia.org/wiki/Self-complementary_graph, https://arxiv.org/pdf/2312.10413, https://arxiv.org/pdf/1308.6139
  - Computer check of weak reconstruction for self-complementary graphs up to 17 vertices: https://arxiv.org/pdf/1012.5995
  - Dammak, Lopez, Pouzet and Si Kaddour, "Hypomorphy of graphs up to complementation", a related but different problem: https://arxiv.org/abs/math/0601118
  - Background, including complement duality: https://en.wikipedia.org/wiki/Reconstruction_conjecture

**Verdict:** not worth keeping. The English is faithful and the exact wording appears to be new, but the content is the conjecture specialised to (G, Gᶜ) plus a classical lemma.
