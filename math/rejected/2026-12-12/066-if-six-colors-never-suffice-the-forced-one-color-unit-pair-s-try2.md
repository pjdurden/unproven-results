# If six colors never suffice, the forced one-color unit pair shows up inside every disk of one fixed radius

- Hypothesis: #66 The plane needs seven colors ([file](../../hypotheses/066-the-plane-needs-seven-colors.md), [Lean](../../formal/H066.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [066-if-six-colors-never-suffice-the-forced-one-color-unit-pair-s-try2.lean](066-if-six-colors-never-suffice-the-forced-one-color-unit-pair-s-try2.lean)

## Result
Assume the Hypothesis. Then there is one radius R > 0 with the following property. For every coloring of the plane with six colors, and every center z, the closed disk of radius R around z contains two points that are exactly distance 1 apart and have the same color.

The Hypothesis only says that a one-color unit pair exists somewhere in the plane, and the coloring can be completely arbitrary (no measurability, no regularity). The Result says much more. A same-colored unit pair has to appear in every region of a fixed size, and that size is the same for all colorings and all locations. So no 6-coloring can push its defects off to infinity. In every 6-coloring, the points that belong to a one-color unit pair are R-dense in the plane.

## How it follows from the hypothesis
1. Suppose no such bound exists at the origin. Then for every natural number N there is a coloring C_N whose closed N-ball around 0 contains no one-color unit pair.
2. Take an ultrafilter U on ℕ that refines the filter of cofinite (eventually large) indices.
3. Fix a point x. Push U forward along n ↦ C_n(x) to get an ultrafilter on the finite set Fin 6. An ultrafilter on a finite set is principal, so there is a color c(x) with C_n(x) = c(x) for U-almost every n. This gives a limit coloring c of the whole plane. (This is the compactness step, done with ultrafilters instead of Tychonoff.)
4. Apply the Hypothesis to c. This gives points x and y at distance 1 with c(x) = c(y).
5. For U-almost every n, three things hold at once: C_n(x) = c(x), C_n(y) = c(y), and n ≥ max(‖x‖, ‖y‖). Since U is a proper filter, some n satisfies all three. For that n, x and y form a one-color unit pair for C_n inside its N = n ball. This contradicts step 1. So some N works at the origin for every coloring.
6. Translate. Given a coloring c and a center z, apply step 5 to the coloring p ↦ c(p + z). Shifting the pair it gives by z yields a one-color unit pair in the disk of radius N + 1 around z. Translation preserves distances.

## Why the hypothesis is needed
Taking z = 0 in the Result gives the Hypothesis back (see `reverse`). So the Result is at least as strong as the Hypothesis, and the Hypothesis is open (it states that the chromatic number of the plane is 7). The Result therefore cannot be proved without it. Getting from the Hypothesis to the Result is not a rescaling or a restriction of colorings. It needs a compactness argument that combines infinitely many separate counterexample colorings into one.

```lean
/-- There is a single radius `R` such that, for every six-coloring of the plane and
every center `z`, the closed disk of radius `R` about `z` contains two points at
distance exactly `1` with the same color. -/
def Result : Prop :=
  ∃ R : ℝ, 0 < R ∧ ∀ (c : Plane → Fin 6) (z : Plane),
    ∃ x y : Plane, dist x z ≤ R ∧ dist y z ≤ R ∧ dist x y = 1 ∧ c x = c y
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: MATCH. The English claim says the same thing as `Result`: one fixed radius R > 0, chosen before the coloring and the center, such that every closed R-disk contains a same-colored pair at distance exactly 1. "R-dense" is just another way of saying this. It does not claim more.

FROM_WILD. `Result` needs the Hypothesis, but only because the two are equivalent by a standard argument, so `Result` is a restatement. The reverse direction (take z = 0) is trivial. The forward direction is the de Bruijn–Erdős compactness theorem (1951). The Hypothesis's own "If true" line already lists this: if six colors never suffice, some finite unit-distance graph G has chromatic number 7. G is finite, so it fits in a disk of some radius R. Translation preserves unit distances, so a copy of G sits in every R-disk around any center z. Each copy forces a same-colored unit pair under any 6-coloring, which is exactly `Result`. The ultrafilter proof in the writeup is Gottschalk's Tychonoff/compactness proof of de Bruijn–Erdős written in Lean terms. The only real input is "six colors fail", and everything else is known mathematics. Under the rule against restatements and against hypotheses used only through a known reduction, this gets NO. The finite-graph form would also be stronger than `Result`, so `Result` adds nothing beyond the hypothesis's stated known consequence.

NOVELTY. Known. The fact that the chromatic number of the plane equals the largest chromatic number of its finite unit-distance subgraphs is textbook (de Bruijn–Erdős 1951; Gottschalk 1951). "Every R-disk contains a monochromatic unit pair" follows from it at once by translation. Search: "de Bruijn–Erdős theorem chromatic number of the plane finite unit distance graph compactness". Sources: https://en.wikipedia.org/wiki/De_Bruijn%E2%80%93Erd%C5%91s_theorem_(graph_theory) ; https://mathworld.wolfram.com/deBruijn-ErdosCompactnessTheorem.html ; https://www.wikiwand.com/en/articles/De_Bruijn–Erdős_theorem_(graph_theory) ; https://arxiv.org/pdf/1305.2765 ; https://arxiv.org/pdf/2112.07665 (probabilistic Hadwiger–Nelson, also gives the finite-graph reduction). Verdict: don't keep. It is the de Bruijn–Erdős compactness theorem restated as a Lean result.
