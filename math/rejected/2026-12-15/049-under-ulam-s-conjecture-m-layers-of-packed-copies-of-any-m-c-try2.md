# Under Ulam's conjecture, m layers of packed copies of any m convex bodies miss at most 0.26^m of any finite point set

- Hypothesis: #49 Ulam's packing conjecture ([file](../../hypotheses/049-ulam-s-packing-conjecture.md), [Lean](../../formal/H049.lean))
- Date: 2026-12-15
- Status: REJECTED
- Lean: [049-under-ulam-s-conjecture-m-layers-of-packed-copies-of-any-m-c-try2.lean](049-under-ulam-s-conjecture-m-layers-of-packed-copies-of-any-m-c-try2.lean)

## Result

Take any finite set F of points in three-space and any m convex bodies K_1, ..., K_m. The bodies may have different shapes and sizes, and an adversary may choose both them and F. Then there are m packings, the i-th made of non-overlapping congruent copies of K_i (rotated and translated, never reflected), that together miss at most (13/50)^m · |F| points of F.

- **One layer:** non-overlapping copies of any single convex body can be placed to cover at least 74% of any finite point set, however the points are arranged.
- **Several layers:** the number of missed points is an integer, so if (13/50)^m · |F| < 1, every point is covered. For example, any 3000 points can be covered completely by six layers, whatever six convex bodies are prescribed, since 3000 · 0.26^6 < 1.

## How it follows from the hypothesis

1. **An explicit ball packing.** Put unit balls at the points √2·(2a+b+c, b, c) with a, b, c integers. A parity argument shows that distinct centres are at distance at least 2 (`int_sep`, `sep`, `fcc_packing`).
2. **Its density.** Translates of a box of volume 4√2 by these centres cover space. Comparing boxes with balls inside a large ball shows that the upper density is at least 0.7402 (`cover`, `count`, `fcc_dens`).
3. **The wild step.** By the hypothesis, every convex body K has packing density at least that of the ball. So K has a packing with upper density above 0.7401 (`one_layer`).
4. **From density to arbitrary points.** The packed region U is measurable, because a packing is countable (`meas`). Average the number of points x of F with v + x in U over all v in a huge ball. If every v caught fewer than 0.74·|F| points, this average would contradict the density of U, so some v catches at least 0.74·|F| (`average`).
5. **Move the packing.** Translating the packing by -v keeps it a packing of K, and it now misses at most 0.26·|F| points of F (`shift`, `shift_packing`, `one_layer`).
6. **Iterate.** Apply step 5 to K_1 and F, then to K_2 and the missed points, and so on. Each layer multiplies the bound on the number of missed points by 0.26 (`main`).

## Why the hypothesis is needed

The case m = 1 already makes a claim about every convex body. Apply it to finer and finer grids of points filling larger and larger balls. The packings it supplies must fill about 74% of those balls, so K must have packings of density at least 0.74. An outright proof of the result would therefore prove a universal 0.74 lower bound for the packing density of convex bodies.

The hypothesis is what supplies that bound for a body about which nothing is known except convexity. The explicit lattice in steps 1 and 2 handles only the ball. Steps 4 to 6 turn a density into a statement about arbitrary finite sets and arbitrary lists of bodies, but they cannot create the density. The result does not claim to give back the full conjecture, since 0.74 is slightly below π/√18.

```lean
/-- The region covered by the copies of `K` listed in `P`. -/
def layer (K : Set E3) (P : Set ((E3 ≃ₗᵢ[ℝ] E3) × E3)) : Set E3 :=
  ⋃ p ∈ P, rigidCopy K p.1 p.2

/-- For any `m` convex bodies and any finite point set `F`, there are `m` packings, the
`i`-th by congruent copies of the `i`-th body, which together miss at most
`(13/50)^m * |F|` points of `F`. -/
def Result : Prop :=
  ∀ (m : ℕ) (K : Fin m → Set E3), (∀ i, IsConvexBody (K i)) →
    ∀ F : Finset E3, ∃ P : Fin m → Set ((E3 ≃ₗᵢ[ℝ] E3) × E3),
      (∀ i, IsPacking (K i) (P i)) ∧
      ((((F : Set E3) \ ⋃ i, layer (K i) (P i)).ncard : ℕ) : ℝ)
        ≤ (13 / 50 : ℝ) ^ m * (F.card : ℝ)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:

**Verdict:** not worth keeping as a new consequence. It repackages the hypothesis's own "If true" line.

**MATCH**
- The quantifiers agree: any m, any convex bodies (possibly different), any finite F, then the packings.
- "Never reflected" is the det = 1 condition. "Non-overlapping" means disjoint interiors, so touching is allowed, which is the standard convention.
- The one-layer claim is the case m = 1.
- The 3000-point example is correct: 0.26^6 ≈ 0.000308916, so 3000 · 0.26^6 ≈ 0.927 < 1.

**FROM_WILD**

The hypothesis is not decorative. Result needs a 0.74 bound for every convex body, and I found no unconditional proof of one. The answer is NO because Result is a restatement of a slightly weakened hypothesis. Write δ(K) for the packing density of K.

1. **Density implies Result.** If δ(K) ≥ 0.7401 for every convex K, a random translate of a dense packing gives m = 1. Induction on the missed points gives every m. So the m-layer form adds nothing beyond m = 1.
2. **Result implies density.** Apply m = 1 to finer and finer grids in a ball of radius R.
   - Only boundedly many copies of K meet that ball, and their boundaries have uniformly small neighbourhoods. The packing therefore fills at least 0.74 − o(1) of the ball's volume.
   - Do this on rapidly growing concentric balls, discarding copies that meet the previous ball. This gives a packing of space with upper density at least 0.74, so δ(K) ≥ 0.74.
3. **Conclusion.** Up to the rounding margin, Result says "every convex body has packing density at least 0.74".
   - By Kepler/Hales, the hypothesis says "every convex body has packing density at least π/√18 ≈ 0.74048".
   - The entry already lists that as its known conditional consequence. Result rounds the constant down and translates it into finite point sets.
   - The write-up's own "Why the hypothesis is needed" section argues step 2, so it effectively concedes this.

The extremal content, that the ball is the worst body, is used only to pass the number 0.74 to each K_i.

**NOVELTY**

I did not find the exact statement: m layers, arbitrary convex bodies in three-space, the (13/50)^m bound, conditional on Ulam. The method is known, though:
- The one-layer step is the averaging argument behind Inaba's theorem that any 10 points in the plane can be covered by disjoint unit disks: randomly shift a dense packing and count expected hits.
- Chun, Kipp and Roch note that the covering problem generalizes to all dimensions and convex bodies K.
- Repeating the step on the missed points is routine greedy iteration.

I worked from search results and summaries, not full papers, so NOT FOUND is not proof of novelty.

**Searches**
- Ulam's conjecture and lower bounds for general convex bodies
- covering finite point sets by non-overlapping congruent copies
- multi-layer (1 − density)^m coverings
- Inaba and disjoint unit disks
- higher-dimensional and convex-body generalizations of Inaba

**URLs**
- [Ulam's packing conjecture](https://en.wikipedia.org/wiki/Ulam's_packing_conjecture): listed as open; no general lower bound given.
- [The 3-ball is a local pessimum for packing](https://arxiv.org/pdf/1212.2551): a local result only.
- [On exact covering with unit disks](https://arxiv.org/pdf/2401.15821): describes Inaba's proof and the generalization to convex bodies; closest match.
- [Any 12 points can be covered by disjoint unit disks](https://arxiv.org/pdf/2612.16399): the same planar problem.
- [Packing-constrained point coverings](https://ar5iv.arxiv.org/html/1101.3468): related by title; not read.
- [Covering and packing with homothets of limited capacity](https://arxiv.org/pdf/2211.09328): a different finite-point problem.
