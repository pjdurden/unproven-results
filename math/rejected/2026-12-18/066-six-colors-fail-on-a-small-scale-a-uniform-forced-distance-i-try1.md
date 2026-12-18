# Six colors fail on a small scale: a uniform forced distance inside the unit disk

- Hypothesis: #66 The plane needs seven colors ([file](../../hypotheses/066-the-plane-needs-seven-colors.md), [Lean](../../formal/H066.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [066-six-colors-fail-on-a-small-scale-a-uniform-forced-distance-i-try1.lean](066-six-colors-fail-on-a-small-scale-a-uniform-forced-distance-i-try1.lean)

## Result
There is a single real number ε > 0 such that every coloring of the closed unit disk with six colors has two points at distance exactly ε with the same color. The colorings are written as maps on the whole plane, but only their values on the disk matter.

The plane statement says nothing about bounded regions. This result says that six colors already fail inside one fixed disk, at one fixed scale, for every coloring at once.

## How it follows from the hypothesis
1. For each n, let A(n) be the set of colorings `c : Plane → Fin 6` with no same-colored pair at distance 1 inside the ball of radius n. A(n) is an intersection, over pairs (x, y) in the ball with dist x y = 1, of the sets {c | c x ≠ c y}.
2. Give Fin 6 the discrete topology. Then `Plane → Fin 6` is a compact product space (Tychonoff). Each set {c | c x ≠ c y} is the preimage of a set in the discrete space Fin 6 × Fin 6 under the continuous map c ↦ (c x, c y), so it is closed. Therefore each A(n) is closed, and hence compact.
3. The sets A(n) decrease as n grows, because a larger ball imposes more constraints.
4. Suppose, for contradiction, that every A(n) is nonempty. Compactness then gives a coloring c that lies in every A(n). Given any unit-distance pair x, y, pick n ≥ max(‖x‖, ‖y‖); since c is in A(n), c x ≠ c y. So c has no same-colored pair at distance 1 anywhere, which contradicts the hypothesis. Hence some n has A(n) empty: every 6-coloring has a same-colored unit-distance pair inside the ball of radius n.
5. Set ε = 1/(n+1). Given a coloring c of the disk, pull it back to the plane as z ↦ c(ε • z). Step 4 gives points x, y with ‖x‖, ‖y‖ ≤ n, dist x y = 1 and the same pulled-back color. The points ε • x and ε • y then lie in the unit disk, are at distance ε·1 = ε, and have the same color under c.
6. The converse also holds. Scaling by ε⁻¹ turns a same-colored pair at distance ε into a same-colored pair at distance 1. So the Result is equivalent to the hypothesis.

## Why the hypothesis is needed
The Result implies the hypothesis (`reverse`). Proving it outright would therefore settle the open Hadwiger–Nelson case that six colors do not suffice. If the hypothesis is false, a 6-coloring of the plane with no same-colored unit pair exists. Rescaling that coloring gives, for every ε > 0, a coloring of the disk with no same-colored pair at distance ε, so the Result is false.

```lean
/-- Colorings with no monochromatic unit-distance pair inside the ball of radius `n`. -/
def avoidSet (n : ℕ) : Set (Plane → Fin 6) :=
  ⋂ x : Plane, ⋂ y : Plane, ⋂ (_ : ‖x‖ ≤ n ∧ ‖y‖ ≤ n ∧ dist x y = 1),
    {c : Plane → Fin 6 | c x ≠ c y}

/-- There is a fixed scale `ε > 0` such that every 6-coloring of the closed unit disk
has two points at distance exactly `ε` with the same color. -/
def Result : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ c : Plane → Fin 6, ∃ x y : Plane,
    ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧ dist x y = ε ∧ c x = c y
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English statement says the same thing as `Result`: there is one fixed ε > 0, the closed unit disk is ‖x‖ ≤ 1, the distance is exactly ε, and it holds for every map `Plane → Fin 6`. The remark that "only their values on the disk matter" is harmless. The "equivalent to the hypothesis" claim appears only in the commentary, not in the result.
- **FROM_WILD:** This is a restatement. The write-up itself says Result ⇔ Hypothesis (step 6 and `reverse`). The argument only uses standard tools: Tychonoff compactness, which is the de Bruijn–Erdős compactness theorem in disguise, plus scaling the plane. It moves from "the whole plane is not 6-colorable" to "a bounded piece is not 6-colorable" and then shrinks that piece into the unit disk. Two points make it uninteresting:
  - The bounded-region step is weaker than the known consequence the proposal already lists. De Bruijn–Erdős gives a *finite* unit-distance graph with chromatic number 7, and any finite graph automatically sits inside some ball.
  - The rescaling step is trivial because the plane looks the same at every scale.
  
  So the result adds nothing beyond the hypothesis itself. It is the hypothesis repackaged through compactness, which is decorative use.
- **NOVELTY:** The underlying fact is textbook: by compactness, the plane's chromatic number equals the largest chromatic number of its finite unit-distance subgraphs. That immediately gives a bounded witness, and scaling gives the ε version. I found no source stating the exact "unit disk, distance ε" wording, but it is an immediate corollary of a classical result. I ran one search: "de Bruijn Erdős compactness chromatic number of the plane finite subgraph bounded region."
- **Verdict:** Don't keep it. It is equivalent to the hypothesis by known compactness and scaling arguments.

Sources:
- [MathWorld: de Bruijn–Erdős Compactness Theorem](https://mathworld.wolfram.com/deBruijn-ErdosCompactnessTheorem.html)
- [Wikipedia: De Bruijn–Erdős theorem (graph theory)](https://en.wikipedia.org/wiki/De_Bruijn%E2%80%93Erd%C5%91s_theorem_(graph_theory))
- [arXiv 2112.07665: Probabilistic formulation of the Hadwiger–Nelson problem](https://arxiv.org/pdf/2112.07665)
- [Scott Aaronson blog: progress on Hadwiger–Nelson](https://www.scottaaronson.com/blog/?p=3697)
