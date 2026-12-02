# Lonely runner implies that a periodic interval coloring avoids any finite set of distances

- Hypothesis: #63 Lonely runner conjecture ([file](../../hypotheses/063-lonely-runner-conjecture.md), [Lean](../../formal/H063.lean))
- Date: 2026-12-02
- Status: REJECTED
- Lean: [063-lonely-runner-implies-that-a-periodic-interval-coloring-avoi-try2.lean](063-lonely-runner-implies-that-a-periodic-interval-coloring-avoi-try2.lean)

## Result
Let D be any finite set of positive reals, with n = |D|. Then there is a length L > 0 with the following property. Cut the real line into the half-open intervals [jL, (j+1)L) and color interval j with the color j mod (n+1). Under this coloring, no two points whose distance lies in D get the same color.

The coloring uses only n+1 colors. Each color class is a periodic union of equal intervals, with period (n+1)L. So for every finite D, the distance graph G(ℝ, D) has a proper (n+1)-coloring of this very simple form.

## How it follows from the hypothesis
1. Enumerate D as d_1, …, d_n. Take n+1 runners with speeds 0, d_1, …, d_n. The speeds are pairwise distinct because the d's are distinct and all positive.
2. Apply the hypothesis to the runner with speed 0. It gives a time t ≥ 0 at which every other runner is at arc distance at least 1/(n+1) from the origin. In other words, ‖t·d‖ ≥ 1/(n+1) for every d in D, where ‖·‖ is the norm on ℝ/ℤ.
3. If t = 0, then ‖0‖ = 0 < 1/(n+1), so D must be empty and any L works (L = 1).
4. If t > 0, set L = 1/((n+1)t). Then x/L = (n+1)t·x.
5. Suppose x and y get the same color. Then ⌊x/L⌋ ≡ ⌊y/L⌋ (mod n+1), so ⌊y/L⌋ − ⌊x/L⌋ = (n+1)m for some integer m.
6. Bound the floors: y/L − x/L lies within distance less than 1 of ⌊y/L⌋ − ⌊x/L⌋. Divide by n+1 to get |t(y−x) − m| < 1/(n+1).
7. The norm on ℝ/ℤ is at most the distance to any integer. This uses ‖r‖ = |r − round r| together with `round_le`. So ‖t·|x−y|‖ < 1/(n+1), handling the signs ±m for the two cases of |x−y|.
8. If |x−y| were in D, this would contradict step 2. So points at a distance in D get different colors.

## Why the hypothesis is needed
Two facts are equivalent here:
- a coloring of exactly this form exists for D;
- some t satisfies ‖t·d‖ ≥ 1/(n+1) for all d in D.

If ‖d/((n+1)L)‖ < 1/(n+1) for some d, then two points at distance d fall into intervals of the same color. So the Result is the lonely runner statement for n+1 runners with one runner at rest, recovered through a coloring construction. That case is open once n+1 exceeds the range where the conjecture has been verified. Greedy or compactness arguments give proper (n+1)-colorings of G(ℝ, D), but they cannot produce one that is periodic by equal intervals. Producing that periodic form is exactly the Diophantine content of the conjecture.

```lean
/-- For every finite set `D` of positive reals there is a length `L > 0` such that coloring
the interval `[jL, (j+1)L)` with color `j mod (|D|+1)` gives any two points at a distance
in `D` different colors. -/
def Result : Prop :=
  ∀ (D : Finset ℝ), (∀ d ∈ D, 0 < d) →
    ∃ L : ℝ, 0 < L ∧ ∀ x y : ℝ, |x - y| ∈ D →
      ⌊x / L⌋ % ((D.card : ℤ) + 1) ≠ ⌊y / L⌋ % ((D.card : ℤ) + 1)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English statement says the same thing as `Result`. For every finite set D of positive reals there is an L > 0 such that coloring each point x with ⌊x/L⌋ mod (|D|+1) never gives the same color to two points whose distance is in D. The "Why the hypothesis is needed" section is commentary, not an extra claim.
- **From the wild part.** `Result` is a restatement of the hypothesis, not a consequence of it. The proof applies the hypothesis to the runner at rest, which is the standard "one runner fixed at speed 0" form of the conjecture: some t has ‖t·d‖ ≥ 1/(n+1) for every d in D. It then sets L = 1/((n+1)t), and the rest is floor arithmetic. The write-up itself admits that the coloring exists exactly when such a t exists. So `Result` is the lonely runner conjecture for n+1 runners in different notation. It is open for the same values of n and gives no new content. The hypothesis is used once, on one specific runner, and the rest is a routine rewrite.
- **Novelty.** The link between the lonely runner conjecture and colorings of distance graphs with |D|+1 colors is classical. Zhu's survey "From rainbow to the lonely runner" builds colorings like this one, of the form ⌊(n+1)tx⌋ mod (n+1), from lonely-runner times to bound the chromatic number of distance graphs. Barajas and Serra state the conjecture as χ_r(D) ≤ |D|+1, a bound on a version of the chromatic number of G(ℤ, D), and used that form to prove the 7-runner case. The Wikipedia article also notes that Zhu used lonely-runner results to compute chromatic numbers of distance graphs. Here the vertices are ℝ instead of ℤ and the speeds are real. That only adds the standard reduction from real to rational speeds and is not new.
- **Search:** "lonely runner conjecture distance graph chromatic number |D|+1 coloring intervals".

Sources:
- [Lonely runner conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Lonely_runner_conjecture)
- [Zhu, From rainbow to the lonely runner: a survey (Taiwanese J. Math.)](https://projecteuclid.org/journals/taiwanese-journal-of-mathematics/volume-12/issue-4/FROM-RAINBOW-TO-THE-LONELY-RUNNER--A-SURVEY-ON/10.11650/twjm/1500404981.pdf)
- [Barajas–Serra, The lonely runner with seven runners](https://arxiv.org/pdf/0710.4495)
- [arXiv 2409.20160](https://www.arxiv.org/pdf/2409.20160)
- [arXiv 1611.03940](https://arxiv.org/pdf/1611.03940)
