# The plane has no circular 6-coloring at any scale

- Hypothesis: #66 The plane needs seven colors ([file](../../hypotheses/066-the-plane-needs-seven-colors.md), [Lean](../../formal/H066.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [066-the-plane-has-no-circular-6-coloring-at-any-scale-try1.lean](066-the-plane-has-no-circular-6-coloring-at-any-scale-try1.lean)

## Result
Take any function f : ℝ² → ℝ and any distance r > 0. Then there are two points x and y at distance exactly r such that f(x) − f(y) is within distance less than 1 of some multiple of 6.

Equivalently, at no scale r is there a map from the plane to the circle ℝ/6ℤ that sends every pair of points at distance r to points at circular distance at least 1. In graph terms, the distance-r graph of the plane has no circular 6-coloring, so its circular chromatic number is not at most 6. This is stronger than saying its ordinary chromatic number is not at most 6. A real-valued potential f is far more flexible than a 6-coloring, because it can vary continuously and wrap around the circle in any way.

## How it follows from the hypothesis
1. (`floor_close`) Suppose ⌊a⌋ ≡ ⌊b⌋ (mod 6), so ⌊a⌋ − ⌊b⌋ = 6m for some integer m. Then a − b − 6m = (a − ⌊a⌋) − (b − ⌊b⌋). Both fractional parts lie in [0, 1), so their difference has absolute value less than 1.
2. (`toNat_mod_lt`) For every integer t, the natural number (t mod 6).toNat is less than 6, so it is a valid color in Fin 6.
3. (`main`) Fix f and r > 0. Color each point z by ⌊f(r·z)⌋ mod 6. This gives a 6-coloring of the plane.
4. Apply the hypothesis to this coloring. It gives points x and y with dist(x, y) = 1 and the same color.
5. Same color means ⌊f(r·x)⌋ ≡ ⌊f(r·y)⌋ (mod 6). By step 1, there is an integer k with |f(r·x) − f(r·y) − 6k| < 1.
6. Scaling multiplies distances by r, so dist(r·x, r·y) = r · 1 = r. The points r·x and r·y are the required pair.
7. (`reverse`) The converse also holds. Given a 6-coloring c, take f = c viewed as a real number in {0, …, 5}, and take r = 1. The number c(x) − c(y) − 6k is an integer with absolute value less than 1, so it is 0. Since |c(x) − c(y)| ≤ 5, this forces k = 0 and c(x) = c(y). So Result is equivalent to the hypothesis.

## Why the hypothesis is needed
Step 7 shows that Result implies the hypothesis. Proving Result without the hypothesis would therefore prove that the chromatic number of the plane is at least 7, which is the open Hadwiger–Nelson problem. The non-trivial part of Result is exactly the claim that six colors are not enough. The floor-mod-6 coloring is how that claim gets passed to arbitrary real-valued maps and to every scale.

```lean
/-- For every real function on the plane and every distance `r > 0`, two points at
distance `r` have values whose difference lies within `1` of a multiple of `6`:
the plane admits no circular `6`-coloring (into `ℝ / 6ℤ`) at any scale. -/
def Result : Prop :=
  ∀ (f : Plane → ℝ) (r : ℝ), 0 < r →
    ∃ x y : Plane, dist x y = r ∧ ∃ k : ℤ, |f x - f y - 6 * (k : ℝ)| < 1
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**MATCH:** The "## Result" paragraph matches the Lean `Result`. The scale-r version follows by rescaling, and "within 1 of a multiple of 6" is exactly "no circular 6-coloring". But the English also claims that ruling out a circular 6-coloring is "stronger than saying its ordinary chromatic number is not at most 6", and says a real-valued potential is "far more flexible than a 6-coloring". Both are false. Every graph satisfies χ − 1 < χ_c ≤ χ, so χ = ⌈χ_c⌉, and "χ_c ≤ 6" is the same statement as "χ ≤ 6". The write-up even shows this itself: step 3 (the floor-mod-6 coloring) turns any circular 6-coloring into an ordinary 6-coloring, and step 7 proves Result ⇔ Hypothesis. So the English contradicts itself and claims more than Result does. That fails "exactly what Result says, no more".

**FROM_WILD:** Result is logically equivalent to the Hypothesis. The write-up's step 7 says so, and it is the standard fact ⌈χ_c⌉ = χ combined with the scale invariance of the plane. So Result is a restatement of Hadwiger–Nelson "χ(ℝ²) ≥ 7" in circular-coloring language. The proof only (a) rescales by r, which is a modelling triviality, and (b) uses the floor trick from χ_c ≤ k to χ ≤ k, which is textbook. Nothing new is derived from the wild part. Under the rules, a restatement gets NO.

**NOVELTY:** The facts χ − 1 < χ_c ≤ χ and χ = ⌈χ_c⌉ are standard: Vince (1988) and Zhu's survey "Circular chromatic number: a survey" (Discrete Math. 229, 2001). Applying them to the unit-distance graph of the plane is immediate and adds no content beyond Hadwiger–Nelson itself. The search turned up no paper stating it specifically for the plane graph, but it is a one-line corollary of known results, so I count it as KNOWN. Not worth keeping.

Sources:
- [Circular coloring – Wikipedia](https://en.wikipedia.org/wiki/Circular_coloring)
- [Coloring graphs by translates in the circle (arXiv 2004.01145), states χ−1 < χ_c ≤ χ](https://arxiv.org/pdf/2004.01145)
- [Zhu, Circular chromatic number: a survey (MaRDI entry)](https://portal.mardi4nfdi.de/wiki/Item:Q5931460)
- [Hatami–Tusserkani, On the complexity of the circular chromatic number (arXiv cs/0701007)](https://arxiv.org/pdf/cs/0701007)
- [MathWorld: Circular Chromatic Number](https://mathworld.wolfram.com/CircularChromaticNumber.html)
