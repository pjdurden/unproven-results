# Hypomorphic graphs on at least 3 vertices have the same number of automorphisms

- Hypothesis: #61 Reconstruction conjecture ([file](../../hypotheses/061-reconstruction-conjecture.md), [Lean](../../formal/H061.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [061-hypomorphic-graphs-on-at-least-3-vertices-have-the-same-numb-try1.lean](061-hypomorphic-graphs-on-at-least-3-vertices-have-the-same-numb-try1.lean)

## Result
Let G and H be finite simple graphs, with G on at least 3 vertices. If G and H have the same deck (they are hypomorphic), then they have the same number of automorphisms: |Aut G| = |Aut H|.

The number of automorphisms is tied to labelled counting. On a fixed vertex set of size n, the number of labelled graphs isomorphic to G is n!/|Aut G|. So the Result says that the deck fixes how many labelled copies G has. As far as I know there is no unconditional proof that the order of the automorphism group can be read off the deck. Kelly's lemma style counting gives subgraph counts, but not the number of symmetries.

## How it follows from the hypothesis
1. Take finite G and H, with G on at least 3 vertices and hypomorphic to H.
2. The Hypothesis gives a graph isomorphism e : G ≃g H.
3. Conjugating by e turns an automorphism f of G into the automorphism e⁻¹ ; f ; e of H (`conjEquiv`). Conjugating by e⁻¹ turns an automorphism g of H back into one of G. Applying both conjugations in either order gives back the map you started with, which you check one vertex at a time with `RelIso.ext` and simp.
4. So Aut G and Aut H are in bijection, and `Nat.card_congr` gives equal cardinalities.

## Why the hypothesis is needed
Without the Hypothesis, the only information linking G and H is that their one-vertex-deleted subgraphs match under some bijection. Nothing known shows that matching decks force G and H to have equally many global symmetries. Each card only shows the automorphisms of a subgraph, and those do not obviously extend to, or count, the automorphisms of the whole graph. The Hypothesis gives an actual isomorphism G ≃ H, and the conjugation in step 3 then carries the whole automorphism group from one graph to the other.

```lean
/-- Hypomorphic finite graphs with at least 3 vertices have equally many automorphisms. -/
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
- **MATCH:** The English and the Lean say the same thing. Both say: if G has at least 3 vertices and G and H are hypomorphic, then |Aut G| = |Aut H|. The Lean version of `Hypomorphic` assumes a bijection V ≃ W, so H automatically has as many vertices as G. The English doesn't say this, but it doesn't claim anything extra either.
- **FROM_WILD (NO):** The hypothesis is only used to get its full conclusion, G ≅ H. After that, the result is just the textbook fact that isomorphic graphs have isomorphic automorphism groups, proved by conjugating. That makes it a special case of the hypothesis. The hypothesis's own entry already says "If true: every graph invariant is determined by the deck", and |Aut G| is one such invariant. No idea in the proof touches the hard part, which is getting an isomorphism out of a hypomorphism. The step that does the work is a 4-line conjugation lemma. This is a decorative corollary and not worth keeping.
- **NOVELTY (KNOWN):** It's known in the sense that "the conjecture implies every isomorphism invariant is reconstructible" is folklore and appears in the hypothesis's own description. I did not confirm whether |Aut G| is known to be reconstructible *without* assuming the conjecture. The search summary said it follows from Kelly's lemma, but it gave no source, and I don't trust that claim. Kelly's lemma gives counts of proper subgraphs, which isn't obviously the same thing. My verdict doesn't depend on settling this: if it is known unconditionally, the hypothesis isn't needed at all; if it isn't, the result is still a trivial weakening of the conjecture.
- **Search:** "reconstruction conjecture number of automorphisms reconstructible from deck".

Sources:
- [Reconstruction conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Reconstruction_conjecture)
- [Alon, Combinatorial reconstruction problems](https://www.tau.ac.il/~nogaa/PDFS/Publications2/Combinatorial%20reconstruction%20problems.pdf)
- [arXiv 1301.4121, An algebraic formulation of the graph reconstruction conjecture](https://arxiv.org/pdf/1301.4121)
- [arXiv 2010.08266, Supercards, Sunshines and Caterpillar Graphs](https://arxiv.org/pdf/2010.08266)
