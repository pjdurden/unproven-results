# Monochromatic unit pairs in every disk of one fixed radius, for every six-coloring of the plane

- Hypothesis: #66 The plane needs seven colors ([file](../../hypotheses/066-the-plane-needs-seven-colors.md), [Lean](../../formal/H066.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [066-monochromatic-unit-pairs-in-every-disk-of-one-fixed-radius-f-try2.lean](066-monochromatic-unit-pairs-in-every-disk-of-one-fixed-radius-f-try2.lean)

## Result
There is one radius R > 0 that works for all six-colorings of the plane at once. For every coloring of the plane with six colors and every center p, the closed disk of radius R around p contains two points at distance exactly 1 that have the same color.

So monochromatic unit pairs are not just present somewhere. In every six-coloring they are spread across the whole plane with gaps of bounded size, and the bound does not depend on the coloring. In particular every six-coloring has infinitely many monochromatic unit pairs, arbitrarily far from any given point.

## How it follows from the hypothesis
1. Suppose Result fails. Then for each n there is a coloring c and a center p such that no monochromatic unit pair lies inside the disk of radius n+1 around p. If we translate the coloring by p, we get a coloring c_n of the plane with no monochromatic unit pair inside the disk of radius n+1 around the origin (lemma `local_bad`).
2. Fix an ultrafilter U on ℕ that refines the filter of tails (`Ultrafilter.of atTop`).
3. For each point z, the values c_n(z) lie in the finite set Fin 6. So exactly one color i satisfies c_n(z) = i for U-almost every n. If no color did, then U-almost every n would avoid all six colors at once, since U is an ultrafilter and the index set is finite, and that is impossible. Call that color col(z). This gives a limit coloring col of the whole plane.
4. Apply the hypothesis to col. This gives points x, y with dist x y = 1 and col x = col y.
5. Choose N ≥ max(‖x‖, ‖y‖). For U-almost every n we have c_n(x) = col x, c_n(y) = col y and n ≥ N. Pick one such n. Then x and y lie in the disk of radius n+1, they are at distance 1, and c_n(x) = c_n(y). This contradicts step 1.

## Why the hypothesis is needed
Result implies the hypothesis immediately: take any center and keep only the pair it gives (`reverse` below). So Result is equivalent to the hypothesis that the plane needs seven colors, which is the open Hadwiger–Nelson question. It cannot be proved outright without settling that question.

The known unconditional bound is that five colors do not suffice. That gives the analogous statement for five colors, not for six. The compactness argument (steps 2 to 5) is what turns a single monochromatic pair per coloring into a uniform radius that serves every coloring and every location.

```lean
/-- There is a single radius `R > 0` such that every six-coloring of the plane has,
inside every closed disk of radius `R`, two points at distance exactly `1` with the
same color. -/
def Result : Prop :=
  ∃ R : ℝ, 0 < R ∧ ∀ (c : Plane → Fin 6) (p : Plane),
    ∃ x y : Plane, dist x p ≤ R ∧ dist y p ≤ R ∧ dist x y = 1 ∧ c x = c y
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English matches Result: one radius R > 0 works for every six-coloring and every center p, and the closed R-disk around p contains a monochromatic unit pair. The "infinitely many pairs, arbitrarily far" sentence is a fair consequence. It adds no extra claim.
- **From the wild part: no.** The write-up itself shows that Result implies the hypothesis right away, so Result is just an equivalent restatement of it. The ultrafilter step (steps 2–5) is the standard de Bruijn–Erdős compactness argument, and that is exactly the known conditional consequence already listed in the hypothesis's "If true" line.
  - Compactness gives a finite unit-distance graph G with chromatic number 7.
  - G is finite, so it fits in some disk of radius D.
  - Translate a copy of G into the D-disk around any p. Every six-coloring then has a monochromatic edge of G inside that disk, so R = D works. That is Result.
  - So the hypothesis does real work only through a well-known compactness reformulation. Nothing new is gained from it. Under the rubric ("restatement" or "known mathematics" from the conditional), the answer is NO.
- **Novelty: known.** The equivalence "plane needs k colors ⇔ some finite unit-distance graph needs k colors" is standard (de Bruijn–Erdős 1951, with choice). It is stated on the Wikipedia Hadwiger–Nelson page and on MathWorld. The uniform-radius form follows from it in one line because finite graphs are bounded. I found no source that states the bounded-radius version separately, but it is a direct corollary of the known equivalence and not a new result.
- **Verdict:** don't keep it. It is a cosmetic reformulation of the hypothesis's own listed consequence.

Sources:
- [Hadwiger–Nelson problem (Wikipedia)](https://en.wikipedia.org/wiki/Hadwiger%E2%80%93Nelson_problem)
- [De Bruijn–Erdős theorem (Wikipedia)](https://en.wikipedia.org/wiki/De_Bruijn%E2%80%93Erd%C5%91s_theorem_(graph_theory))
- [de Bruijn–Erdős Compactness Theorem (MathWorld)](https://mathworld.wolfram.com/deBruijn-ErdosCompactnessTheorem.html)
- [Chromatic Properties of the Euclidean Plane (ar5iv)](https://ar5iv.arxiv.org/html/1509.03667)
