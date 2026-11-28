# A graph with the same deck as its complement is self-complementary, with a complementing permutation of Sachs–Ringel cycle type

- Hypothesis: #61 Reconstruction conjecture ([file](../../hypotheses/061-reconstruction-conjecture.md), [Lean](../../formal/H061.lean))
- Date: 2026-11-28
- Status: REJECTED
- Lean: [061-a-graph-with-the-same-deck-as-its-complement-is-self-complem-try2.lean](061-a-graph-with-the-same-deck-as-its-complement-is-self-complem-try2.lean)

## Result
Let G be a finite simple graph on at least 3 vertices that is hypomorphic to its complement Gᶜ. That is, some bijection σ of the vertices makes each card G − v isomorphic to the complement card Gᶜ − σv. Then some permutation φ of the vertices is an isomorphism from G onto Gᶜ, and φ has this cycle structure:
- φ fixes at most one vertex.
- Every other cycle of φ has length divisible by 4.

In particular, G is self-complementary.

## How it follows from the hypothesis
1. G and Gᶜ have the same number of vertices and are hypomorphic. Applying the reconstruction conjecture to the pair (G, Gᶜ) gives an isomorphism φ : G ≃g Gᶜ. This is the only use of the hypothesis.
2. Toggle lemma (`compl_toggle`). For distinct a and b, G.Adj (φ a) (φ b) holds exactly when G.Adj a b fails. So φ turns every edge into a non-edge and every non-edge into an edge.
3. Iterating (`adj_iter`), by induction on n. For distinct a and b, {φⁿa, φⁿb} is an edge of G exactly when the truth of "{a, b} is an edge" matches the truth of "n is even".
4. At most one fixed point. Suppose φx = x and φy = y with x ≠ y. Then the toggle lemma says xy is an edge exactly when it is not, which is a contradiction.
5. Let k be the minimal period of x under φ. If k = 0 or k = 1, the claim holds. Otherwise φx ≠ x, and φᵏ fixes both x and φx. Applying step 3 to the pair {x, φx} forces k to be even, so k = 2m with 0 < m < k.
6. Let y = φᵐx. Then y ≠ x, because m is less than the minimal period. Also φᵐy = φᵏx = x, so φᵐ swaps x and y. Adjacency is symmetric, so step 3 applied to {x, y} forces m to be even. Therefore 4 divides k.

## Why the hypothesis is needed
Without the conjecture, "G and Gᶜ have the same deck" only gives quantities that can be counted from the deck. For example, Kelly's lemma gives equal edge counts, and hence n ≡ 0 or 1 (mod 4). It gives no actual map from G onto Gᶜ. The Result produces an explicit complementing permutation with a rigid cycle type, which implies G ≅ Gᶜ. It is not known unconditionally whether every graph with the same deck as its complement is self-complementary. The hypothesis supplies the isomorphism, and steps 2 to 6 then pin down its cycle structure.

```lean
/-- A graph on at least 3 vertices whose deck equals the deck of its complement admits a
complementing permutation with at most one fixed point and all other cycle lengths
divisible by 4. -/
def Result : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    3 ≤ Fintype.card V → Hypomorphic G Gᶜ →
    ∃ φ : G ≃g Gᶜ,
      (∀ x y : V, (⇑φ) x = x → (⇑φ) y = y → x = y) ∧
      ∀ x : V, Function.minimalPeriod (⇑φ) x = 1 ∨ 4 ∣ Function.minimalPeriod (⇑φ) x
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English matches the Lean. The Lean asks for an isomorphism φ : G ≃g Gᶜ with at most one fixed point, where every orbit has minimal period 1 or a multiple of 4. On a finite set, minimal period 0 never happens. Self-complementarity follows straight from φ existing. The English adds nothing beyond that.
- **The wild part is used only as a special case.** The hypothesis is used once, with H set to Gᶜ, to get G ≅ Gᶜ. Everything after that (steps 2 to 6) is the classical Sachs–Ringel theorem (1962/1963): any complementing permutation of a self-complementary graph has at most one fixed point, and all its other cycle lengths are divisible by 4. That theorem is textbook material and doesn't touch the deck at all. So the Result is just "reconstruction for the pair (G, Gᶜ)" plus a known theorem. The only new content is the corollary "hypomorphic to its complement implies self-complementary", which is the conjecture applied to one H. The cycle-type part is decoration. This is the case the rubric says to mark NO.
- **Novelty.** The cycle-structure part is well known (Sachs, Ringel). The reduction "reconstruction implies that a graph hypomorphic to its complement is self-complementary" is immediate. My search didn't turn up a paper about that specific corollary, but there is nothing to it beyond the instantiation, so I'm calling the whole thing KNOWN.
- **Search run:** "self-complementary graph complementing permutation cycle lengths divisible by 4 at most one fixed point Sachs Ringel; graph hypomorphic to its complement reconstruction". It confirmed the Sachs–Ringel theorem and returned nothing on the hypomorphic-to-complement question.
- **Verdict:** not worth keeping.

Sources:
- [arXiv 1708.02309 – Complete Minors of Self-Complementary Graphs (Sachs's theorem, Thm 2)](https://arxiv.org/pdf/1708.02309)
- [Trotignon, On the structure of self-complementary graphs, arXiv 1308.6139](https://arxiv.org/pdf/1308.6139)
- [Electronic J. Combin. v14i1r62](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v14i1r62/pdf)
- [Wikipedia – Self-complementary graph](https://en.wikipedia.org/wiki/Self-complementary_graph)
- [arXiv 2110.10416](https://arxiv.org/pdf/2110.10416)
- [Wikipedia – Reconstruction conjecture](https://en.wikipedia.org/wiki/Reconstruction_conjecture)
