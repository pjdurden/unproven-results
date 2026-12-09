# The lonely runner conjecture gives every finite set of nonzero distances on the real line a measurable (n+1)-coloring

- Hypothesis: #63 Lonely runner conjecture ([file](../../hypotheses/063-lonely-runner-conjecture.md), [Lean](../../formal/H063.lean))
- Date: 2026-12-09
- Status: PROVED IN LEAN from the hypothesis (no extra axioms); proof attempts without the hypothesis failed (evidence, not proof); not reviewed by a human
- Lean: [063-the-lonely-runner-conjecture-gives-every-finite-set-of-nonze.lean](063-the-lonely-runner-conjecture-gives-every-finite-set-of-nonze.lean)

## Result
Take any n nonzero real numbers d_1, ..., d_n. Assuming the hypothesis, there is a Borel measurable coloring c : ℝ → {0, ..., n} with n+1 colors such that x and x + d_i always get different colors, for every real x and every i. Put another way, the distance graph on ℝ with distance set {d_1, ..., d_n} has Borel measurable chromatic number at most n+1. The d_i can repeat and need not be commensurable.

## How it follows from the hypothesis
1. **Anti-approximation (lemma `anti`).** Let S be the set of values of d. No d_i is 0, so 0 is not in S, and |S| = m ≤ n. Make m+1 runners: one with speed 0 and one for each element of S. Their speeds are pairwise distinct, so the hypothesis applies to the speed-0 runner. It gives a time t at which every runner with speed s in S is at arc distance at least 1/(m+1) ≥ 1/(n+1) from the origin.
2. On the unit circle, the arc distance from 0 to the point t·s equals |ts − round(ts)|. So ‖t·d_i‖ ≥ 1/(n+1) for every i.
3. **The coloring.** Define c(x) = ⌊(n+1)·frac(t x)⌋, which takes values in {0, ..., n}. It is Borel measurable because it is a composition of x ↦ t x, `Int.fract`, scaling, `Nat.floor` and a map out of ℕ, and each of these is measurable.
4. **Properness.** Suppose c(x + d_i) = c(x). Then (n+1)·frac(t(x+d_i)) and (n+1)·frac(tx) have the same floor, so they differ by less than 1. So frac(t(x+d_i)) − frac(tx) has absolute value less than 1/(n+1). This difference equals t d_i − z, where z = ⌊t(x+d_i)⌋ − ⌊tx⌋ is an integer. Since |t d_i − round(t d_i)| ≤ |t d_i − z|, this gives ‖t d_i‖ < 1/(n+1), which contradicts step 2.

## Why the hypothesis is needed
Each vertex of this graph has degree up to 2n. The general Borel coloring bounds for bounded-degree graphs (greedy or Brooks-type) give about 2n colors. When the d_i are not commensurable, the components are dense orbits of a finitely generated subgroup of ℝ, so ordering a component like the integers and coloring greedily does not work. A measurable coloring with only n+1 colors needs one dilation t that keeps every t·d_i at least 1/(n+1) from the integers, and that is what the lonely runner hypothesis supplies. With the best unconditional gap of about 1/(2n), the same construction gives only about 2n colors.

```lean
/-- Every finite family of `n` nonzero distances on the real line admits a Borel measurable
proper coloring with `n + 1` colors: points at any of the given distances get distinct colors. -/
def Result : Prop :=
  ∀ (n : ℕ) (d : Fin n → ℝ), (∀ i, d i ≠ 0) →
    ∃ c : ℝ → Fin (n + 1), Measurable c ∧ ∀ (x : ℝ) (i : Fin n), c (x + d i) ≠ c x
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: NOT FOUND

NOTES:

**1. MATCH.** The English claim says the same thing as the Lean `Result`: for n nonzero reals d_i (repeats allowed, not necessarily commensurable), there is a Borel measurable map c : ℝ → Fin (n+1) with c(x+d_i) ≠ c(x) for every x and i. The extra sentence about "Borel measurable chromatic number ≤ n+1" is an equivalent restatement, not a stronger claim. I don't see any hidden weakening, such as a trivial instance or an extra modelling assumption.

**2. FROM_WILD.** I could not find an unconditional proof of this result. These are the obvious routes and why each falls short:
- **Without measurability it's easy.** Order each component by the real order. Each vertex then has exactly n neighbours to its left, so every finite subgraph is n-degenerate and (n+1)-colourable, and de Bruijn–Erdős gives an (n+1)-colouring of the whole graph. That colouring is not measurable, though, so all the difficulty is in the Borel requirement.
- **Commensurable distances are easy too.** If all d_i are rational multiples of one g, take a periodic optimal colouring f of the integer distance graph G(ℤ, D) and set c(x) = f(⌊x/g⌋). That needs no hypothesis.
- **The general case needs more than known tools.** The components are dense orbits of a free ℤ^r action. The known Borel bounds give too many colours: Borel Brooks for graphs of finite Borel asymptotic dimension gives about 2n, and the 2χ−1 bound gives 2n+1. The unconditional lonely-runner gap of about 1/(2n) also gives only about 2n colours.

So for general n, the n+1 bound does seem to need the hypothesis, and it uses it non-trivially: one speed-0 runner plus runners at speeds d_i give a single dilation t with ‖t·d_i‖ ≥ 1/(n+1). Two caveats:
- **Small n is already known.** The lonely runner conjecture is proved for small numbers of runners (k ≤ 7 classically, with recent arXiv claims for 8 and 9, which I did not open). So the result is unconditional for small n, and only the general-n statement depends on the open part.
- **It's the standard corollary.** This is the textbook "LRC ⇒ dilation colouring" argument (Zhu; Liu's survey; Barajas–Serra for circulants), moved from ℤ to ℝ with "Borel" added. It is a valid consequence, not a restatement of the hypothesis, but it is close to folklore. I'm moderately confident there's no unconditional descriptive-set-theory proof, but I couldn't rule one out, for example a tiling or "twelve tiles"-style argument for ℤ^r actions.

**3. NOVELTY.** I didn't find the Borel/measurable real-line version stated anywhere. The integer version, and colouring distance graphs via LRC dilations, is well known, and Eggleton–Erdős–Skilton's "Colouring the real line" is the classical related work. I could not see that paper's content.

**Verdict:** It's legitimate, but it's a cosmetic variant of a known corollary. Keep it only as a minor, low-value entry.

Searches run:
- "Borel chromatic number distance graph real line finite distance set lonely runner measurable coloring" (extended)
- "measurable/Borel chromatic number" "distance graph" "lonely runner" (extended)

Sources:
- [Barajas & Serra, The lonely runner with seven runners (EJC)](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v15i1r48/pdf)
- [arXiv 0710.4495](https://arxiv.org/pdf/0710.4495)
- [Circular chromatic number of distance graphs with distance sets of cardinality 3](https://www.researchgate.net/publication/229774426_Circular_chromatic_number_of_distance_graphs_with_distance_sets_of_cardinality_3)
- [On the chromatic number of circulant graphs](https://www.researchgate.net/publication/223848715_On_the_chromatic_number_of_circulant_graphs)
- [Riesz products and the LRC: a wider gap of loneliness](https://arxiv.org/pdf/2511.16636)
- [Barely lonely runners](https://arxiv.org/pdf/2610.40694)
- [Sequences of Integers with Three Missing Separations](https://arxiv.org/pdf/1611.03940)
- [Distance graphs with maximum chromatic number](https://www.researchgate.net/publication/354084711_Distance_graphs_with_maximum_chromatic_number)
