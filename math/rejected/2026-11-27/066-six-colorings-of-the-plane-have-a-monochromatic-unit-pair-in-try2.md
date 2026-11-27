# Six-colorings of the plane have a monochromatic unit pair in every disk of some fixed radius

- Hypothesis: #66 The plane needs seven colors ([file](../../hypotheses/066-the-plane-needs-seven-colors.md), [Lean](../../formal/H066.lean))
- Date: 2026-11-27
- Status: REJECTED
- Lean: [066-six-colorings-of-the-plane-have-a-monochromatic-unit-pair-in-try2.lean](066-six-colorings-of-the-plane-have-a-monochromatic-unit-pair-in-try2.lean)

## Result
There is a radius R > 0 with the following property. For every coloring of the Euclidean plane with six colors, and every disk of radius R wherever it is placed, the disk contains two points at distance exactly 1 that have the same color.

The Hypothesis only says that a monochromatic unit pair exists somewhere. The Result says such pairs occur in every disk of one fixed size R, the same R for all 6-colorings and all centers.

## How it follows from the hypothesis
1. Give the 6 colors the discrete topology. The space of all colorings, Plane → colors, is then compact by Tychonoff's theorem.
2. For each n, let S_n be the set of colorings that have no monochromatic unit pair inside the closed disk of radius n around the origin. S_n is an intersection of sets of the form {c : c x ≠ c y}. Each such set is the complement of the open set ⋃_a {c x = a} ∩ {c y = a}, so it is closed. Therefore each S_n is closed, and hence compact.
3. The sets S_n are nested: S_{n+1} ⊆ S_n.
4. Suppose every S_n were nonempty. By compactness (Cantor's intersection theorem), some coloring c lies in all of them. By the Hypothesis, c has a monochromatic unit pair x, y. Both points lie in the disk of radius n for any n ≥ max(‖x‖, ‖y‖), which contradicts c ∈ S_n. So some S_n is empty. That means every 6-coloring has a monochromatic unit pair inside the disk of radius n about the origin.
5. Translation: given a coloring c and a center p, apply step 4 to the coloring z ↦ c(z + p). Shift the resulting pair by p. This gives a monochromatic unit pair within distance n ≤ n + 1 =: R of p.

## Why the hypothesis is needed
Suppose the Hypothesis fails. Then some 6-coloring of the plane has no monochromatic unit pair anywhere, and that single coloring makes the Result false for every R and every center. So the Result cannot hold without the Hypothesis.

What the Hypothesis adds is the existence of a pair. The proof turns that into a uniform statement through the compactness argument (step 4), which needs the Hypothesis applied to the limit coloring. The translation argument (step 5) then spreads it to every center. In the other direction the Result implies the Hypothesis right away, so this is a strengthening of how the Hypothesis can be stated, not a weaker consequence of it.

```lean
/-- There is a fixed radius `R > 0` such that every 6-coloring of the plane has,
inside every closed disk of radius `R`, two points at distance exactly 1 with
the same color. -/
def Result : Prop :=
  ∃ R : ℝ, 0 < R ∧ ∀ (c : Plane → Fin 6) (p : Plane),
    ∃ x y : Plane, dist x p ≤ R ∧ dist y p ≤ R ∧ dist x y = 1 ∧ c x = c y
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: **Verdict: not worth keeping.** The Result is just the Hypothesis restated through a standard compactness argument.

- **MATCH:** The English matches the Lean. There is one R > 0 that works for every 6-coloring and every center. The disk is closed (`dist ≤ R`), and the pair is at distance exactly 1 with equal colors. The English claims nothing beyond that.
- **FROM_WILD:** The proof does need the Hypothesis, but the Result adds nothing to it. The Result trivially implies the Hypothesis, and the writeup admits this ("the Result implies the Hypothesis right away"). So the two are equivalent, and the Result is a restatement. The only work in the proof is the de Bruijn–Erdős compactness argument (Tychonoff on colorings into a finite set, then nested closed sets). That is standard and already listed under "If true" in the entry: a finite 7-chromatic unit distance graph. Any finite graph fits in a disk of some radius R₀. Since unit distance is unchanged by translation, every translate of the graph is also a unit distance graph, which gives the Result with R = R₀ straight away. The "uniform radius" is the conditional consequence already stated in the entry, written out in one more step.
- **NOVELTY:** Known. The de Bruijn–Erdős theorem says the chromatic number of the plane equals the largest chromatic number of its finite unit-distance subgraphs. Its use for Hadwiger–Nelson is textbook material. Search: "de Bruijn Erdős theorem chromatic number of the plane finite unit distance graph compactness".

Sources:
- [De Bruijn–Erdős theorem (graph theory), Wikipedia](https://en.wikipedia.org/wiki/De_Bruijn%E2%80%93Erd%C5%91s_theorem_(graph_theory))
- [MathWorld: de Bruijn–Erdős Theorem](https://mathworld.wolfram.com/deBruijn-ErdosTheorem.html)
- [Coloring distance graphs: a few answers and many questions (arXiv 1305.2765)](https://arxiv.org/pdf/1305.2765)
- [Scott Aaronson, "Amazing progress on longstanding open problems"](https://www.scottaaronson.com/blog/?p=3697)
