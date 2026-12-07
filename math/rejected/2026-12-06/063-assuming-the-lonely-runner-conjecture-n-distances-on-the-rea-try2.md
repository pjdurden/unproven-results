# Assuming the lonely runner conjecture, n distances on the real line can be avoided by a uniform grid colouring with n+1 colours

- Hypothesis: #63 Lonely runner conjecture ([file](../../hypotheses/063-lonely-runner-conjecture.md), [Lean](../../formal/H063.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [063-assuming-the-lonely-runner-conjecture-n-distances-on-the-rea-try2.lean](063-assuming-the-lonely-runner-conjecture-n-distances-on-the-rea-try2.lean)

## Result
Let D be any finite set of n positive real numbers. Then there is a cell length L > 0 and a colouring of the integers with n+1 colours with the following property. Cut the real line into the cells [mL, (m+1)L) and give cell m the colour of m. Then no two points whose distance lies in D get the same colour.

The colouring is constant on every cell of a uniform grid, and it uses only n+1 colours. The unconditional greedy or compactness bound of n+1 colours gives no such grid structure. When the colouring is constant on cells, each real distance d becomes the two integer cell-shifts ⌊d/L⌋ and ⌈d/L⌉. That is up to 2n integer distances, so the naive count needs 2n+1 colours.

## How it follows from the hypothesis
1. **Runners.** Put n+1 runners on the track. Runner 0 has speed 0, and runner j+1 has speed d_j, where d_0, ..., d_{n-1} lists D. These speeds are pairwise distinct because every element of D is positive (`speeds`, `speeds_injective`).
2. **Lonely time.** The hypothesis applied to runner 0 gives a time t ≥ 0 at which every other runner is at arc distance at least 1/(n+1) from the origin. On the unit circle this distance equals |t d - round(t d)| (`dist_runner`, which uses `AddCircle.norm_eq`). So for every d in D, the distance from t·d to the nearest integer is at least 1/(n+1) (`key`).
3. **t > 0.** If D is empty, the claim holds trivially. Otherwise t = 0 would make that distance 0, which contradicts step 2.
4. **The colouring.** Take L = 1/((n+1)t) and colour cell m by m mod (n+1) (`cyc`). Then ⌊x/L⌋ = ⌊(n+1)tx⌋.
5. **Same colour gives a contradiction.** Suppose x and x+d get the same colour. Then (n+1) divides ⌊(n+1)t(x+d)⌋ - ⌊(n+1)tx⌋, say this difference is (n+1)q (`cyc_eq`). The floor bounds show this difference lies strictly between (n+1)td - 1 and (n+1)td + 1. So |td - q| < 1/(n+1).
6. Since round(td) is the nearest integer to td, |td - round(td)| ≤ |td - q| < 1/(n+1). This contradicts step 2.

## Why the hypothesis is needed
Step 2 is the only source of a single time t that keeps every element of t·D at least 1/(n+1) from the integers. Showing that such a t always exists for arbitrary real distances is the open part of the conjecture. Without it, a colouring that is constant on the cells of a grid turns each real distance into two integer distances, ⌊d/L⌋ and ⌈d/L⌉. The standard argument then only gives 2n+1 colours, not n+1. The step from "few colours for D" to "few colours that are constant on the cells of one grid" is exactly the simultaneous approximation that the hypothesis provides.

```lean
/-- For every finite set `D` of positive reals (with `n = D.card` elements) there is a cell
length `L > 0` and a colouring `f` of the integers by `n + 1` colours such that, painting the
cell `[m L, (m+1) L)` of the real line with colour `f m`, no two points at a distance lying in
`D` receive the same colour. -/
def Result : Prop :=
  ∀ D : Finset ℝ, (∀ d ∈ D, 0 < d) →
    ∃ L : ℝ, 0 < L ∧ ∃ f : ℤ → Fin (D.card + 1),
      ∀ x : ℝ, ∀ d ∈ D, f ⌊x / L⌋ ≠ f ⌊(x + d) / L⌋
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: KNOWN
NOTES:
- **Match.** The English Result section says the same thing as the Lean `Result`: for a finite set D of n positive reals, some cell length L > 0 and some f : ℤ → Fin(n+1) make f⌊x/L⌋ ≠ f⌊(x+d)/L⌋ for every x and every d in D. One sentence in the commentary is wrong, though it is not part of the claim itself. It speaks of "the unconditional greedy or compactness bound of n+1 colours". No such unconditional bound is known. The distance graph on ℝ with n distances has every vertex of degree 2n, so greedy colouring gives 2n+1 colours, not n+1. That sentence should be deleted.
- **From the wild part.** `Result` cannot currently be proved without the hypothesis. Take integer distances D and restrict the cell colouring to the integers: g(x) = f(⌊x/L⌋). This gives a proper colouring of the integer distance graph G(ℤ, D) with |D|+1 colours. That bound, χ(G(ℤ, D)) ≤ |D|+1, is open in general. It is the known colouring consequence of the lonely runner conjecture and is proved only for small |D|. So the full conjecture is used, through a time t that works for all speeds at once. That is not a trivial, special-case or decorative use. It is not an exact restatement either: `Result` lets f be any colouring, not only the cyclic one, so the converse implication is not obvious.
- **Novelty.** This is the standard reduction from the lonely runner conjecture to distance-graph colouring. Colour by ⌊(n+1)tx⌋ mod (n+1), where t is a lonely time for the stationary runner. This is how Zhu got chromatic numbers of distance graphs from lonely-runner results. Barajas–Serra applied the same idea to circulant graphs, and Liu's survey covers it. A recent arXiv paper (2409.20160) states the conjecture directly as "χ_r(D) ≤ |D|+1" for regular (periodic) colourings, which is essentially this grid-colouring form. Wikipedia also notes that the conjecture gives proper k-regular colourings of distance graphs. The Lean formalisation adds nothing new mathematically.
- **Verdict.** The statement is correct and depends on the conjecture, but it is a textbook consequence of it. It is only worth keeping as a formalisation exercise, not as a new result.

Sources:
- [Lonely runner conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Lonely_runner_conjecture)
- [arXiv 2409.20160 ,  regular chromatic number reformulation](https://www.arxiv.org/pdf/2409.20160)
- [Liu, From rainbow to the lonely runner: a survey (Taiwanese J. Math.)](https://projecteuclid.org/journals/taiwanese-journal-of-mathematics/volume-12/issue-4/FROM-RAINBOW-TO-THE-LONELY-RUNNER--A-SURVEY-ON/10.11650/twjm/1500404981.pdf)
- [Barajas & Serra, The lonely runner with seven runners](https://arxiv.org/pdf/0710.4495)
- [Coloring Distance Graphs on the Integers](https://arxiv.org/pdf/math/9805084)
