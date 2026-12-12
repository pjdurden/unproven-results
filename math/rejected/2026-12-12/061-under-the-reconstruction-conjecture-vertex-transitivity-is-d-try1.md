# Under the reconstruction conjecture, vertex-transitivity is determined by the deck

- Hypothesis: #61 Reconstruction conjecture ([file](../../hypotheses/061-reconstruction-conjecture.md), [Lean](../../formal/H061.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [061-under-the-reconstruction-conjecture-vertex-transitivity-is-d-try1.lean](061-under-the-reconstruction-conjecture-vertex-transitivity-is-d-try1.lean)

## Result

Take two finite simple graphs G and H, where G has at least 3 vertices. Suppose they are hypomorphic, meaning some bijection σ between their vertex sets makes G - v isomorphic to H - σ(v) for every vertex v. Then G is vertex-transitive (for any two vertices there is an automorphism sending one to the other) exactly when H is.

## How it follows from the hypothesis

1. **Transfer lemma.** Let e : G ≅ H be a graph isomorphism and suppose G is vertex-transitive. Then H is vertex-transitive. To see this, take two vertices v, w of H. Vertex-transitivity of G gives an automorphism φ of G with φ(e⁻¹ v) = e⁻¹ w. The composite e ∘ φ ∘ e⁻¹ is an automorphism of H, and it sends v to e(e⁻¹ w) = w.
2. **Apply the hypothesis.** G and H are hypomorphic and G has at least 3 vertices. The reconstruction hypothesis therefore gives an isomorphism e : G ≅ H.
3. **Both directions.** Applying step 1 to e shows that if G is vertex-transitive then so is H. Applying step 1 to e⁻¹ gives the converse.

## Why the hypothesis is needed

The deck only gives local information. If G is vertex-transitive, all its cards G - v are isomorphic, so all of H's cards are isomorphic too. H is then regular, and every card of H is the same. That still does not show that H has automorphisms moving any vertex to any other. Two vertices u and v can have G - u isomorphic to G - v without any automorphism carrying u to v. Such vertices are called pseudosimilar, and they do occur. So equal decks do not visibly force an automorphism group that acts transitively. The reconstruction hypothesis supplies a global isomorphism G ≅ H, and that isomorphism is what lets the automorphisms of G be carried over to H.

```lean
/-- A graph is vertex-transitive when its automorphism group acts transitively on vertices. -/
def IsVertexTransitive {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ v w : V, ∃ φ : G ≃g G, φ v = w

def Result : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W),
    3 ≤ Fintype.card V →
    Hypomorphic G H →
    (IsVertexTransitive G ↔ IsVertexTransitive H)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English statement says what Result says and nothing more: G has at least 3 vertices, G and H are hypomorphic, and then G is vertex-transitive exactly when H is.
- **Hypothesis used trivially.** The proof uses the hypothesis exactly once, to get an isomorphism G ≅ H. Everything after that is the standard fact that vertex-transitivity survives isomorphism. The wild content of the conjecture plays no role.
- **Result is already true without the hypothesis.** Regular graphs are known to be reconstructible.
  - The deck determines the degree sequence (Kelly–Ulam counting, for n ≥ 3).
  - Every vertex-transitive graph is regular, so if G is vertex-transitive, any H with the same deck is regular of the same degree k.
  - Take any card G − v and add back a vertex joined to every vertex of degree k−1. This rebuilds the graph uniquely, so G ≅ H with no conjecture needed.
  - Result is therefore a special case of a classical theorem. The conditional framing adds nothing.
- **The "Why the hypothesis is needed" section is wrong.** It says that once H is regular with all cards isomorphic, nothing forces H to be vertex-transitive. In fact, regular reconstruction gives H ≅ G at that point. Pseudosimilar vertices are irrelevant here.
- **Searches.** One search: "regular graphs are reconstructible Kelly lemma reconstruction conjecture". Sources that say regular graphs are known to be reconstructible:
  - [Wikipedia: Reconstruction conjecture](https://en.wikipedia.org/wiki/Reconstruction_conjecture)
  - [Lean formalization, Reconstruction/Regular](https://samuelschlesinger.github.io/reconstruction-conjecture/docs/Reconstruction/Regular.html)
  - [Kostochka et al., 3-regular graphs are 2-reconstructible](https://arxiv.org/pdf/1908.01258)
  - [Bondy–Murty notes, §2.7](https://faculty.etsu.edu/gardnerr/5340/notes-Bondy-Murty-GT/Bondy-Murty-GT-2-7.pdf)
- **Verdict.** Not worth keeping.
