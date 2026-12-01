# A function on the plane that moves every unit pair by at least 1 has range wider than 5

- Hypothesis: #66 The plane needs seven colors ([file](../../hypotheses/066-the-plane-needs-seven-colors.md), [Lean](../../formal/H066.lean))
- Date: 2026-12-01
- Status: REJECTED
- Lean: [066-a-function-on-the-plane-that-moves-every-unit-pair-by-at-lea-try1.lean](066-a-function-on-the-plane-that-moves-every-unit-pair-by-at-lea-try1.lean)

## Result

Let f be any real-valued function on the Euclidean plane with |f(x) − f(y)| ≥ 1 whenever |x − y| = 1. Then the values of f do not fit in any closed interval of length 5: for every real a, some point p has f(p) < a or f(p) > a + 5.

The bound is close to best possible. The standard hexagonal 7-coloring, with colors read as the numbers 0, …, 6, gives such an f whose range fits in [0, 6]. So under the hypothesis, the smallest possible range width for such an f lies in (5, 6]. The Lean file also proves the converse, Result → Hypothesis, so the Result is equivalent to the wild claim and is not a weaker shadow of it.

## How it follows from the hypothesis

1. Suppose the Result fails for some f and a. Then a ≤ f(p) ≤ a + 5 for every point p, so f(p) − a lies in [0, 5].
2. Color each point p by n(p) = ⌊f(p) − a⌋₊, the natural-number floor. Because 0 ≤ f(p) − a ≤ 5 < 6, n(p) < 6, so this is a coloring with values in Fin 6.
3. The hypothesis gives points x, y with dist x y = 1 and n(x) = n(y).
4. Equal floors put both f(x) − a and f(y) − a in the same interval [n, n + 1). So |f(x) − f(y)| < 1.
5. This contradicts the condition |f(x) − f(y)| ≥ 1 for unit pairs.

For the converse: given a 6-coloring c with no monochromatic unit pair, set f(p) = c(p) as a real number. Distinct colors differ by at least 1, so f moves every unit pair by at least 1, yet every value lies in [0, 5]. That contradicts the Result.

## Why the hypothesis is needed

The Result implies the Hypothesis (theorem `reverse` below), so proving the Result outright would show that the chromatic number of the plane is at least 7. That is the open Hadwiger–Nelson question. The only fact used against a counterexample is the hypothesis's guarantee that the 6-coloring from step 2 has a monochromatic unit pair. Without it, nothing rules out a function with range inside [0, 5] that separates every unit pair.

```lean
/-- Any real function on the plane that changes by at least 1 across every pair of
points at distance 1 has range not contained in any closed interval of length 5. -/
def Result : Prop :=
  ∀ f : Plane → ℝ, (∀ x y : Plane, dist x y = 1 → 1 ≤ |f x - f y|) →
    ∀ a : ℝ, ∃ p : Plane, f p < a ∨ a + 5 < f p
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES: **Recommendation: don't keep this.** It is the Hypothesis restated, not a new result.

- **MATCH:** The English claim fits the Lean statement. "Does not fit in any closed interval of length 5" is the same as "for every a there is a p with f p < a or f p > a+5". The extra remarks also hold up. The hexagonal 7-coloring, read as the numbers 0..6, gives a separating f with range in [0,6], so the bound is near-sharp. The writeup also says the converse holds, which is right.

- **FROM_WILD:** The Result does depend on the Hypothesis, but only because the two are trivially equivalent. The forward direction just takes the floor of f − a to get a 6-coloring. The converse just reads the colors as real numbers. The writeup admits this itself ("Result → Hypothesis, so the Result is equivalent to the wild claim"). So the Result is the Hypothesis written as a real-valued function, which is exactly a restatement. Nothing new comes out of the wild assumption. Compare a non-trivial consequence: the finite 7-chromatic unit distance graph you get from de Bruijn–Erdős.

- **NOVELTY:** I searched for "Hadwiger–Nelson real-valued function |f(x)−f(y)| ≥ 1 unit distance range interval" and found no source stating this exact form. The results only covered the standard problem: the bounds of 4 and 7, de Bruijn–Erdős, and the probabilistic and measurable variants. It is a folklore-level rewording, so not finding it in print doesn't make it worth anything.

Sources:
- [Hadwiger–Nelson problem (Wikipedia)](https://en.wikipedia.org/wiki/Hadwiger%E2%80%93Nelson_problem)
- [MathWorld: Hadwiger–Nelson Problem](https://mathworld.wolfram.com/Hadwiger-NelsonProblem.html)
- [Probabilistic formulation of the Hadwiger–Nelson problem (arXiv 2112.07665)](https://arxiv.org/pdf/2112.07665)
- [arXiv 2411.05931](https://arxiv.org/html/2411.05931v1)
- [NSF PAR 10528651](https://par.nsf.gov//servlets/purl/10528651)
