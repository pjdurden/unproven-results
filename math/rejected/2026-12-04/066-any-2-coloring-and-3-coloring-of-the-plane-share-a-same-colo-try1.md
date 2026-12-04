# Any 2-coloring and 3-coloring of the plane share a same-color pair at every distance

- Hypothesis: #66 The plane needs seven colors ([file](../../hypotheses/066-the-plane-needs-seven-colors.md), [Lean](../../formal/H066.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [066-any-2-coloring-and-3-coloring-of-the-plane-share-a-same-colo-try1.lean](066-any-2-coloring-and-3-coloring-of-the-plane-share-a-same-colo-try1.lean)

## Result
Take any distance r > 0. Color the plane with 2 colors, and separately color it again with 3 colors. Then there are two points at distance exactly r that get the same color in both colorings at once.

Put another way: split the plane once into 2 parts and once into 3 parts. Some two points at distance r then lie in the same part of the first split and in the same part of the second.

## How it follows from the hypothesis
1. Fix r > 0, a 2-coloring `a` and a 3-coloring `b`. Combine them into one 6-coloring by sending a point p to the pair (a(r·p), b(r·p)) in Fin 2 × Fin 3. The bijection `finProdFinEquiv : Fin 2 × Fin 3 ≃ Fin 6` turns that pair into a single color.
2. The hypothesis gives two points x and y with dist x y = 1 that get the same combined color.
3. The bijection is injective, so the pairs (a(r·x), b(r·x)) and (a(r·y), b(r·y)) are equal. Comparing each coordinate gives a(r·x) = a(r·y) and b(r·x) = b(r·y).
4. Scaling by r multiplies distances by |r| = r. So dist (r·x) (r·y) = r · 1 = r, and r·x and r·y are the two points we need.
5. The converse also holds. Through the same bijection, a 6-coloring splits into a 2-coloring and a 3-coloring, and taking r = 1 gives the hypothesis back. So the Result is equivalent to the Hypothesis.

## Why the hypothesis is needed
The Result implies the Hypothesis (see `reverse`). A proof of the Result without the hypothesis would therefore show that the chromatic number of the plane is at least 7, which is an open problem.

Looking at each coloring on its own does not help either. Each of the two colorings separately has many same-color pairs at distance r. The Result needs one pair that works for both colorings at the same time, at every scale. That is exactly the claim that no 6-coloring avoids a unit distance.

```lean
/-- For every distance `r > 0`, any 2-coloring and any 3-coloring of the plane
have two points at distance exactly `r` that agree in both colorings. -/
def Result : Prop :=
  ∀ r : ℝ, 0 < r → ∀ (a : Plane → Fin 2) (b : Plane → Fin 3),
    ∃ x y : Plane, dist x y = r ∧ a x = a y ∧ b x = b y
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: Not worth keeping. The Result is a disguised restatement of the Hypothesis, and the writeup admits this in step 5 and the `reverse` direction.
- **Why it matches:** The English claim ("any 2-coloring and any 3-coloring share a pair at distance r that gets the same color in both") says exactly what `Result` says, with nothing added.
- **Why FROM_WILD is NO:** It is a restatement. A pair (2-coloring, 3-coloring) is the same thing as a 6-coloring, through Fin 2 × Fin 3 ≃ Fin 6. Allowing any distance r > 0 adds nothing either, because scaling the plane is a similarity and the problem is the same at every scale. Changing coordinates like this is a standard first remark about the Hadwiger–Nelson problem, not new mathematics. The writeup's own "why the hypothesis is needed" section argues that the two statements are equivalent, which is exactly the restatement case the criteria tell me to reject. Nothing beyond the hypothesis's own content is derived.
- **Why NOVELTY is KNOWN:** I didn't find this exact product-coloring wording in print (one standard search). But it is just the definition of χ(ℝ²) ≥ 7 with the 6 colors written as pairs, plus the well-known fact that the problem doesn't depend on scale. So I count it as known/folklore. It says nothing new about the Hadwiger–Nelson problem.

Sources:
- [Hadwiger–Nelson problem (Wikipedia)](https://en.wikipedia.org/wiki/Hadwiger%E2%80%93Nelson_problem)
- [The chromatic number of the plane is at least 5 (de Grey)](https://arxiv.org/pdf/1804.02385)
- [Chromatic Properties of the Euclidean Plane](https://ar5iv.arxiv.org/html/1509.03667)
- [Chromatic Number of the Plane (cut-the-knot)](https://www.cut-the-knot.org/proofs/ChromaticNumber.shtml)
