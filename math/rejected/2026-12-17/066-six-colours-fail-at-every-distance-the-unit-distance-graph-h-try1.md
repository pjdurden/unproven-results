# Six colours fail at every distance: the unit distance graph has no homomorphism into a 6-colourable graph

- Hypothesis: #66 The plane needs seven colors ([file](../../hypotheses/066-the-plane-needs-seven-colors.md), [Lean](../../formal/H066.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [066-six-colours-fail-at-every-distance-the-unit-distance-graph-h-try1.lean](066-six-colours-fail-at-every-distance-the-unit-distance-graph-h-try1.lean)

## Result
Fix any real number r > 0, any graph G (on any vertex set, finite or infinite) that can be properly coloured with 6 colours, and any map f sending points of the Euclidean plane to vertices of G. Then some two points of the plane at distance exactly r are sent to vertices that are not adjacent in G.

In other words, for every scale r, the graph on the plane joining points at distance r has no graph homomorphism into any graph of chromatic number at most 6. The target graph can be the complete graph K6, a Kneser graph, an infinite 6-colourable graph, and so on.

## How it follows from the hypothesis
1. Let C be a proper 6-colouring of G, so adjacent vertices of G get different colours.
2. Colour the plane by p ↦ C(f(r·p)). This is a colouring of the plane with 6 colours.
3. The hypothesis gives points x, y with dist(x, y) = 1 and C(f(r·x)) = C(f(r·y)).
4. Scaling gives dist(r·x, r·y) = |r|·dist(x, y) = r.
5. If f(r·x) and f(r·y) were adjacent in G, then C would give them different colours, which contradicts step 3. So r·x and r·y are the required pair.

## Why the hypothesis is needed
Take r = 1, G = K6 (the complete graph on 6 vertices, coloured by the identity) and f any colouring c of the plane with 6 colours. In K6, two vertices are non-adjacent exactly when they are equal, so the Result then says that c gives the same colour to two points at distance 1. That is the Hypothesis, and the `reverse` theorem below proves this direction. So the Result is equivalent to the Hypothesis and cannot be proved without it. It is still an open problem whether the Hypothesis is true.

```lean
/-- For every scale `r > 0`, no map from the plane into a 6-colourable graph sends
every pair of points at distance `r` to adjacent vertices. -/
def Result : Prop :=
  ∀ (V : Type) (G : SimpleGraph V), G.Colorable 6 →
    ∀ r : ℝ, 0 < r → ∀ f : Plane → V,
      ∃ x y : Plane, dist x y = r ∧ ¬ G.Adj (f x) (f y)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: Not worth keeping. The Result is the Hypothesis written a different way, and the submission says so itself.

- **MATCH:** The English description says exactly what the Lean `Result` says and nothing more: for every r > 0, every 6-colourable graph G and every map f, some pair of points at distance r goes to non-adjacent vertices. "Non-adjacent" also covers the case where both points go to the same vertex, and both versions handle that the same way. The headline "no homomorphism into a 6-colourable graph" is a fair summary. The proof's scaling map p ↦ r·p is only checked at a high level, which is fine because Lean has verified it.

- **FROM_WILD:** NO. The Result is a restatement. The submission's own `reverse` theorem shows Result ⇔ Hypothesis by taking r = 1 and G = K6. Going from Hypothesis to Result adds only two facts:
  1. Scaling by r is a similarity, so the chromatic number of the plane is the same at every distance.
  2. A graph homomorphism into a k-colourable graph gives a k-colouring by composition. This is the standard definition of "k-colourable", since a graph is k-colourable exactly when it maps homomorphically into K_k.

  Neither step uses anything beyond the Hypothesis itself. The Hypothesis is still the open Hadwiger–Nelson question (whether χ ≥ 7), and the Result is equally open. Nothing new follows.

- **NOVELTY:** KNOWN. Both ingredients are textbook. The chromatic number of the plane does not depend on which distance is forbidden (Soifer, *The Mathematical Coloring Book*; Wikipedia's Hadwiger–Nelson article). Saying "χ(G) ≤ k" is the same as saying G has a homomorphism into K_k (Hell–Nešetřil, *Graphs and Homomorphisms*). I ran one web search on the homomorphism formulation of the chromatic number of the plane. It turned up the standard literature on the problem: de Grey's χ ≥ 5 and the work on finite subgraphs, fractional chromatic number and other norms. I found no paper presenting this formulation as a new result, which fits it being folklore. I could not open or check the OpenAI link that claims five colours do not suffice, and the verdict does not depend on it.

Sources:
- [Hadwiger–Nelson problem (Wikipedia)](https://en.wikipedia.org/wiki/Hadwiger%E2%80%93Nelson_problem)
- [de Grey, The chromatic number of the plane is at least 5 (arXiv 1804.02385)](https://arxiv.org/abs/1804.02385v2)
- [Chromatic Properties of the Euclidean Plane (arXiv 1509.03667)](https://ar5iv.arxiv.org/html/1509.03667)
- [The fractional chromatic number of the plane is at least 4 (arXiv 2311.10069)](https://arxiv.org/pdf/2311.10069)
- [Coloring distance graphs on the plane (arXiv 2201.04499)](https://arxiv.org/pdf/2201.04499)
