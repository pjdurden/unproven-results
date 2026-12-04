# The reconstruction conjecture implies hypomorphic graphs have automorphism groups of the same order

- Hypothesis: #61 Reconstruction conjecture ([file](../../hypotheses/061-reconstruction-conjecture.md), [Lean](../../formal/H061.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [061-the-reconstruction-conjecture-implies-hypomorphic-graphs-hav-try1.lean](061-the-reconstruction-conjecture-implies-hypomorphic-graphs-hav-try1.lean)

## Result
Take two finite simple graphs G and H, where G has at least 3 vertices. If G and H are hypomorphic (they have the same deck of one-vertex-deleted subgraphs), then they have the same number of automorphisms: |Aut(G)| = |Aut(H)|.

Many graph invariants are already known to be determined by the deck without assuming the conjecture. Examples are the number of edges, the degree sequence, connectedness, regularity and the chromatic polynomial (Kelly's lemma, Tutte). The order of the automorphism group is not on that list. No unconditional proof is known that it is determined by the deck.

## How it follows from the hypothesis
1. Let G on V and H on W be hypomorphic, with |V| ≥ 3. The hypothesis then gives a graph isomorphism e : G ≃g H.
2. Conjugating by e gives a bijection between automorphism groups: Aut(G) → Aut(H), f ↦ e ∘ f ∘ e⁻¹. Its inverse is g ↦ e⁻¹ ∘ g ∘ e. Both round trips are the identity. This uses only e⁻¹(e x) = x and e(e⁻¹ y) = y (`autConj`).
3. Bijective sets have the same cardinality (`Nat.card_congr`), so |Aut(G)| = |Aut(H)|.

## Why the hypothesis is needed
Hypomorphism only says that each card G - v matches some card H - σ(v), each through its own isomorphism. Those local isomorphisms need not combine into anything global. In particular, nothing forces a symmetry of G to correspond to a symmetry of H.

The deck does carry partial information about Aut. For example, it determines how many automorphisms each card has. But going from the cards' symmetries to the whole graph's symmetries is still an open problem. The deck is not known to determine |Aut(G)| for all graphs.

What makes the result true is the conjecture's global isomorphism. That is exactly the content the hypothesis supplies. The rest of the argument is transport of structure.

```lean
/-- Hypomorphic finite graphs on at least 3 vertices have equally many automorphisms. -/
def Result : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W),
    3 ≤ Fintype.card V →
    Hypomorphic G H →
    Nat.card (G ≃g G) = Nat.card (H ≃g H)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English statement matches the Lean `Result` exactly. Both say that if G and H are finite and hypomorphic, and G has at least 3 vertices, then |Aut(G)| = |Aut(H)|. `Nat.card (G ≃g G)` is the order of the automorphism group. The English adds nothing beyond that.
- **From the wild part: no.** The conjecture is used in a trivial, instantiated way. It hands over a global isomorphism e : G ≃ H, and the rest is transport of structure: conjugating by e gives |Aut(G)| = |Aut(H)|. The same argument would show that any isomorphism-invariant quantity is equal for hypomorphic graphs. The hypothesis entry already says this ("If true: Every graph invariant is determined by the deck"), so `Result` is one special case of the conjecture's own stated consequence. The submission's argument that the hypothesis is "needed" only says the unconditional statement is open. It doesn't make the derivation interesting: none of the content of reconstruction is used. One side point: the corollary is weaker than the conjecture, but that doesn't help, because the deduction is pure substitution.
- **Novelty.** "If the reconstruction conjecture holds, then every isomorphism invariant is reconstructible" is folklore. It's built into what reconstructibility means and is stated in the hypothesis itself. My search ("reconstruction conjecture automorphism group order reconstructible from deck") found no unconditional theorem that |Aut(G)| is reconstructible. It also found nothing that would make this particular conditional corollary new. Related work ties automorphisms to reconstruction, but none of it makes this result non-trivial.
- **Verdict:** not worth keeping. It's a decorative corollary.

Sources:
- [Wikipedia: Reconstruction conjecture](https://en.wikipedia.org/wiki/Reconstruction_conjecture)
- [Modular Decomposition and the Reconstruction Conjecture (arXiv 1112.1509)](https://arxiv.org/pdf/1112.1509)
- [Kocay, Partial automorphisms and the reconstruction conjecture](https://resolve.cambridge.org/core/services/aop-cambridge-core/content/view/640C6BB6DDA6677E4C7694098111FA94/S1446788700022291a.pdf/partial-automorphisms-and-the-reconstruction-conjecture.pdf)
- [Alon et al., Combinatorial reconstruction problems](https://www.tau.ac.il/~nogaa/PDFS/Publications2/Combinatorial%20reconstruction%20problems.pdf)
- [arXiv 2102.01942](https://arxiv.org/pdf/2102.01942v1)
