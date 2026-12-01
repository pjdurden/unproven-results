# Striped colorings of the line that avoid n given distances

- Hypothesis: #63 Lonely runner conjecture ([file](../../hypotheses/063-lonely-runner-conjecture.md), [Lean](../../formal/H063.lean))
- Date: 2026-12-01
- Status: REJECTED
- Lean: [063-striped-colorings-of-the-line-that-avoid-n-given-distances-try1.lean](063-striped-colorings-of-the-line-that-avoid-n-given-distances-try1.lean)

## Result
Let D be any set of n positive real numbers. Then there is a width L > 0 with the following property. Cut the real line into consecutive intervals [jL, (j+1)L) for integers j, and give interval j the color j mod (n+1). In this coloring, no two points of the same color are at a distance that belongs to D.

So for any n distances, n+1 colors are enough, and the coloring can be a periodic pattern of equal stripes.

## How it follows from the hypothesis
1. List D as d_1, …, d_n. Take n+1 runners with speeds 0, d_1, …, d_n. These speeds are distinct because the d_i are distinct and positive (`Fin.cons_injective_iff`).
2. Apply the hypothesis to the runner with speed 0. This gives a time t ≥ 0 at which every other runner is at arc distance at least 1/(n+1) from the origin. On the unit circle, the arc distance of the point s from 0 is |s - round s|. So for every d in D, |td - round(td)| ≥ 1/(n+1) (`key_lemma`).
3. If t = 0, that inequality fails for every d. So D is empty and any L works.
4. If t > 0, set L = 1/((n+1)t). Then x/L = (n+1)tx. Suppose x and y get the same color. Then the floors of (n+1)tx and (n+1)ty differ by a multiple of n+1, say -(n+1)m. Since each number is within 1 of its floor, |(n+1)t(x-y) + (n+1)m| < 1 (`close_of_same_color`).
5. Let d = |x - y| be in D. Then td is within distance |t(x-y) + m| of the integer ∓m. Since `round_le` says the nearest integer is at least as close, (n+1)|td - round(td)| < 1. This contradicts step 2.

## Why the hypothesis is needed
The statement is equivalent to the lonely runner conjecture with real speeds. Going backwards, take runner i and set D to the distinct nonzero values of |v_j - v_i|; there are m ≤ k-1 of them. A striped (m+1)-coloring of width L gives the time t = 1/((m+1)L). At that time runner i is at distance at least 1/(m+1) ≥ 1/k from all the others. So proving Result outright would settle the open conjecture for every number of runners.

Elementary methods do not reach n+1 colors with equal stripes. A measure argument gives about 2n colors. Greedy and compactness arguments give n+1 colors, but the colorings they produce are not equal stripes, and nothing simpler than the lonely runner statement is known to force them into that form.

```lean
/-- Color of the point `x` when the line is cut into consecutive intervals of width `L`
which are colored cyclically with `m + 1` colors. -/
def stripeColor (L : ℝ) (m : ℕ) (x : ℝ) : ℤ := ⌊x / L⌋ % ((m : ℤ) + 1)

/-- For every finite set `D` of `n` positive distances there is a stripe width `L > 0` such
that the cyclic striped coloring of the real line with `n + 1` colors never gives the same
color to two points whose distance lies in `D`. -/
def Result : Prop :=
  ∀ D : Finset ℝ, (∀ d ∈ D, 0 < d) →
    ∃ L : ℝ, 0 < L ∧ ∀ x y : ℝ, |x - y| ∈ D →
      stripeColor L D.card x ≠ stripeColor L D.card y
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English text says the same thing as `Result`. D is a finite set of n positive reals. You get a width L > 0, intervals [jL, (j+1)L) coloured j mod (n+1), and no two same-coloured points sit at a distance in D. That is exactly `stripeColor L D.card` with `⌊x/L⌋ % (n+1)`. Nothing extra is claimed.
- **From the wild part: NO, because Result is a restatement of the hypothesis.** By the submission's own account in "Why the hypothesis is needed", Result is equivalent to the lonely runner conjecture with real speeds. Step 2 of the proof is the textbook "view obstruction / one runner at rest" form: there is a time t with ‖t·d‖ ≥ 1/(n+1) for every d in D. A stripe width L = 1/((n+1)t) is the same statement in different words. Going from that inequality to stripes is a few lines of floor-function work, with nothing new in it. So the hypothesis is not used to reach a real consequence. The result is just the conjecture rewritten as a colouring of the line. Proving Result would prove the conjecture, and the conjecture gives Result almost immediately. The "speculative" consequences named in the hypothesis (the view-obstruction problem in every dimension) are never touched.
- **Novelty: KNOWN.** The link between the lonely runner conjecture and colouring the line or integers while avoiding a set of distances is standard. Eggleton, Erdős and Skilton started colouring the real line with forbidden distances in 1985. Zhu and later Liu's survey write the conjecture as a distance-graph colouring bound: for a set D of positive integers with gcd 1, the circular chromatic number is at most |D|+1. Periodic colourings built from a "good time" t, like these stripes, are the usual way that bound is proved. Cusick's reformulation and the known reduction from real to integer speeds cover the real-speed version used here. My search found no source using the word "stripes", but that is only a change of presentation.
- **Searches:** "lonely runner conjecture equivalent coloring real line distance graph n+1 colors stripes".

Sources:
- [Lonely runner conjecture – Wikipedia](https://en.wikipedia.org/wiki/Lonely_runner_conjecture)
- [Liu, "From rainbow to the lonely runner: a survey on coloring parameters of distance graphs" (Taiwanese J. Math)](https://projecteuclid.org/journals/taiwanese-journal-of-mathematics/volume-12/issue-4/FROM-RAINBOW-TO-THE-LONELY-RUNNER--A-SURVEY-ON/10.11650/twjm/1500404981.pdf)
- [The lonely runner with seven runners (arXiv 0710.4495)](https://arxiv.org/pdf/0710.4495)
- [Nine and ten lonely runners (arXiv 2511.22427)](https://arxiv.org/pdf/2511.22427)
- [arXiv 2409.20160](https://www.arxiv.org/pdf/2409.20160)
