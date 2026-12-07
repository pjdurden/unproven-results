# Six colors imply that the plane has no 2-fold coloring with eight colors

- Hypothesis: #66 The plane needs seven colors ([file](../../hypotheses/066-the-plane-needs-seven-colors.md), [Lean](../../formal/H066.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [066-six-colors-imply-that-the-plane-has-no-2-fold-coloring-with-try2.lean](066-six-colors-imply-that-the-plane-has-no-2-fold-coloring-with-try2.lean)

## Result
Suppose every point of the Euclidean plane is given two different colors out of a palette of eight. Then some two points at distance exactly 1 share at least one color.

Put another way, the unit distance graph of the plane has no 2-fold coloring with 8 colors, so its 2-fold chromatic number is at least 9. A 2-fold 8-coloring would give a fractional coloring of weight 8/2 = 4. To exclude it without the hypothesis, one would need a finite unit distance graph with fractional chromatic number above 4. The finite-graph lower bounds on the fractional chromatic number of the plane that I know of are all below 4. Density bounds for measurable unit-distance-avoiding sets do not apply here, because the assignment can be arbitrary.

## How it follows from the hypothesis
1. Define a 6-coloring on pairs of colors from {0,…,7}. For a pair {a,b}, let m = min(a,b) and use color min(m,5). Pairs whose smaller entry is 0 through 4 get that entry as their color. Every pair inside {5,6,7} gets color 5. This is the standard 6-coloring of the Kneser graph KG(8,2).
2. This coloring is proper on KG(8,2): two disjoint pairs never get the same color. If the shared color is below 5, both pairs contain the same element m, so they are not disjoint. If it is 5, both pairs lie inside {5,6,7}. Two disjoint pairs there would need four distinct values from a set of three, which is impossible. In Lean this is `kneser_proper`.
3. Take any 2-fold 8-coloring f of the plane. Compose it with the Kneser coloring to get an ordinary 6-coloring of the plane.
4. Apply the hypothesis to this 6-coloring. It gives points x and y at distance 1 whose pairs f(x) and f(y) get the same Kneser color.
5. By step 2, f(x) and f(y) are not disjoint, so x and y share a color.

## Why the hypothesis is needed
The Result is a strictly weaker relative of χ(ℝ²) ≥ 7, but it still lies beyond what is known unconditionally.

- The known lower bound χ(ℝ²) ≥ 5 does not give it. KG(8,2) has chromatic number 6, so a 5-chromatic finite unit distance graph can map into it without contradiction.
- The fractional route is not enough either. Ruling out 2-fold 8-colorings needs fractional chromatic number strictly above 4. The finite-graph lower bounds I know of are below 4.
- The hypothesis supplies exactly the missing step: KG(8,2) is 6-colorable, so the plane cannot be mapped into it.

```lean
/-- In every assignment of two distinct colors out of eight to each point of the plane,
some two points at distance exactly 1 share a color. Equivalently, the unit distance
graph of the plane has no 2-fold coloring with 8 colors. -/
def Result : Prop :=
  ∀ f : Plane → Fin 8 × Fin 8, (∀ p, (f p).1 ≠ (f p).2) →
    ∃ x y : Plane, dist x y = 1 ∧
      ((f x).1 = (f y).1 ∨ (f x).1 = (f y).2 ∨ (f x).2 = (f y).1 ∨ (f x).2 = (f y).2)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN

NOTES:

**1. MATCH.** The Lean `Result` gives each point an ordered pair of distinct colours from Fin 8. It then asks for two points at distance 1 whose pairs share a colour; the four disjuncts cover every way that can happen. That is exactly "the plane has no 2-fold 8-colouring", which is what the English says. Using ordered pairs instead of sets doesn't change anything. The English adds "2-fold chromatic number ≥ 9", which is the same statement. Nothing extra is claimed.

**2. FROM_WILD: NO. The Result now follows from recent published work without the hypothesis.**
- The submission's "why the hypothesis is needed" section rests on one claim: no finite unit-distance graph is known with fractional chromatic number above 4. That claim is out of date.
- Dúcz and Varga, arXiv:2606.28157 (submitted 26 June 2026), say they prove there is a finite unit-distance graph G in the plane with independence ratio strictly below 1/4. They state this implies the fractional chromatic number of the plane is strictly above 4. It is a recent preprint and may not be peer reviewed yet.
- That kills the Result with a one-line count. Take G with n vertices. In a 2-fold 8-colouring of the plane, each colour class restricted to G is an independent set, so it has fewer than n/4 vertices. The 8 classes together then cover fewer than 8·(n/4) = 2n vertex–colour slots, but every vertex needs 2. Contradiction.
- So the Result is a direct corollary of known (if very recent) mathematics. It does not depend on χ(ℝ²) ≥ 7.
- Even setting that aside, the hypothesis is used only through a textbook step. KG(8,2) has a proper 6-colouring, so you compose and apply the hypothesis. The output is just a weak multicolouring shadow of the hypothesis.
- Background: Matolcsi, Ruzsa, Varga and Zsámboki (arXiv:2311.10069) had already proved the plane's fractional chromatic number is at least 4. They conjectured that every finite unit-distance graph has fractional chromatic number below 4, and Dúcz–Varga disprove that conjecture.

**3. NOVELTY: KNOWN.** No source states "no 2-fold 8-colouring" word for word, but it follows from Dúcz–Varga by the counting argument above.

Searches run:
- "2-fold coloring of the plane unit distance multichromatic number lower bound"
- "finite unit distance graph fractional chromatic number greater than 4 plane"

Verdict: not worth keeping. The Result is already implied by recent unconditional work, and the step from the hypothesis is the standard Kneser-graph argument.

Sources:
- [Dúcz & Varga, "A unit-distance graph in the plane with independence ratio below 1/4", arXiv:2606.28157](https://arxiv.org/abs/2606.28157)
- [Matolcsi, Ruzsa, Varga, Zsámboki, "The fractional chromatic number of the plane is at least 4", arXiv:2311.10069](https://arxiv.org/abs/2311.10069v4)
- [Parts, "On upper bounds for the multi-fold chromatic numbers of the plane", arXiv:2206.12630](https://arxiv.org/pdf/2206.12630)
- [Grytczuk et al., "Fractional and j-fold colouring of the plane", arXiv:1506.01887](https://arxiv.org/abs/1506.01887)
- [Cranston & Rabern, "The fractional chromatic number of the plane", arXiv:1501.01647](https://arxiv.org/pdf/1501.01647)
