# The sunflower conjecture forces uniform families with no r-sunflower to have exponentially small density

- Hypothesis: #59 Sunflower conjecture ([file](../../hypotheses/059-sunflower-conjecture.md), [Lean](../../formal/H059.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [059-the-sunflower-conjecture-forces-uniform-families-with-no-r-s-try2.lean](059-the-sunflower-conjecture-forces-uniform-families-with-no-r-s-try2.lean)

## Result

Fix r. Assume the Erdős–Rado sunflower conjecture. Then there is a constant D > 0 with the following property. Let n, k and s be natural numbers with s ≤ k and D·s ≤ n − k. Let F be a family of k-element subsets of {0, …, n−1} in which no r distinct members form a sunflower. Then

  |F| · 2^s ≤ C(n, k).

So F covers at most a 2^(−s) fraction of all k-subsets. If s is taken to be about min(k, (n−k)/D), that fraction is exponentially small in min(k, n−k). In the middle layer (k = n/2), an r-sunflower-free family has at most C(n, n/2) · 2^(−n/(2D)) members.

## How it follows from the hypothesis

1. **Choosing C.** The hypothesis gives a constant C₀ for r. Use C = C₀ + 1 ≥ 1 instead. This still works, because a larger base only weakens the condition C^k < |F|. Set D = 2C and t = k − s.
2. **Links are sunflower-free (`link_card_le`).** Take any set T of size t. Remove T from each member of F that contains T. The new sets have size s, and the map A ↦ A \ T is injective on those members. Suppose r of the new sets formed a sunflower with kernel Y. Adding T back to each of them would give r distinct members of F forming a sunflower with kernel Y ∪ T. That is impossible, so this link of T is r-sunflower-free. The hypothesis then bounds the number of members of F containing T by C^s.
3. **Double counting.** Count pairs (A, T) with A in F, T ⊆ A and |T| = t. Each A gives C(k, t) such pairs. Each of the C(n, t) possible sets T gives at most C^s pairs, by step 2. So |F| · C(k, t) ≤ C(n, t) · C^s.
4. **A binomial identity.** C(n, k) · C(k, t) = C(n, t) · C(n−t, s). Together with step 3, this gives |F| · C(n−t, s) ≤ C(n, k) · C^s.
5. **A lower bound for binomials (`pow_le_choose_aux`).** If B·s ≤ m, then B^s ≤ C(m, s). The proof is by induction, using (m+1)·C(m, s) = C(m+1, s+1)·(s+1). Here n − t ≥ n − k ≥ 2C·s, so (2C)^s ≤ C(n−t, s).
6. **Conclusion.** Steps 4 and 5 give |F| · 2^s · C^s ≤ C(n, k) · C^s. Cancelling C^s > 0 leaves |F| · 2^s ≤ C(n, k).

## Why the hypothesis is needed

Without the conjecture, the best known bound for the links in step 2 is the Alweiss–Lovett–Wu–Zhang bound and its refinements. These have the form (c_r log s)^s, not C^s. Running the same argument with that bound only gives a density of about exp(−(n−k)/log(n−k)). Then no fixed constant D makes the density at most 2^(−s) for every s with D·s ≤ n − k. The single-exponential bound with one uniform D comes from the conjecture's C^s bound on every link.

The result is not a restatement of the hypothesis. It bounds the density of a family inside a fixed ground set, which the hypothesis does not talk about. Its proof needs the link construction, a double count and a binomial estimate. In the middle layer it gives an Erdős–Szemerédi-type bound of the form (2 − ε)^n for uniform families. No such bound is known unconditionally for general r.

```lean
/-- `F` contains no `r` distinct members forming a sunflower. -/
def SunflowerFree (r : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  ∀ S : Finset (Finset ℕ), S ⊆ F → S.card = r → ¬ IsSunflowerFamily S

/-- Exponentially small density of sunflower-free uniform families: an
`r`-sunflower-free family of `k`-subsets of `{0,…,n-1}` has at most a `2^{-s}`
fraction of all `k`-subsets, whenever `s ≤ k` and `D * s ≤ n - k`. -/
def Result : Prop :=
  ∀ r : ℕ, ∃ D : ℕ, 0 < D ∧ ∀ n k s : ℕ, ∀ F : Finset (Finset ℕ),
    F ⊆ Finset.powersetCard k (Finset.range n) → SunflowerFree r F →
    s ≤ k → D * s ≤ n - k → F.card * 2 ^ s ≤ n.choose k
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: KNOWN

NOTES:

**1. MATCH.** The "Result" section of the English says what the Lean `Result` says. It has the same order of quantifiers (fix r, then a constant D > 0, then all n, k, s and F), and the same conditions s ≤ k and D·s ≤ n−k. "No r distinct members form a sunflower" is `SunflowerFree r`. The conclusion |F|·2^s ≤ C(n,k) is the same. The middle-layer remark is a correct special case (s ≈ n/(2D)). The edge cases do no harm. When k > n, F is empty. When r = 0, `SunflowerFree 0 F` is false because the empty S is vacuously a sunflower, so the statement holds vacuously.

One problem sits outside the formal statement. The supporting sentence "No such bound [(2−ε)^n] is known unconditionally for general r" is now probably out of date. arXiv 2610.26686 (Bucić–He–Lee, 19 Oct 2026, not yet checked by anyone) claims the Erdős–Szemerédi conjecture for every r: any r-sunflower-free family of subsets of [n] has size at most c_r^n with c_r < 2. If that holds, the middle-layer corollary highlighted in the English is already known without the conjecture. The text should be reworded.

**2. FROM_WILD.** The Result depends on the bound of C^s on every link, with a single constant for all s. That is the open, single-exponential part of the conjecture. Known results do not give the full statement:
- **Alweiss–Lovett–Wu–Zhang / Rao bounds.** Their links grow like (c_r log s)^s. Run through the same argument, these give a density of only about exp(−(n−k)/log(n−k)), and no single D works for every layer.
- **Unconditional Erdős–Szemerédi bound c_r^n.** Even granting Bucić–He–Lee, this does not imply the Result in unbalanced layers. Take k = s and n = (D+1)s. The Result then needs |F| ≤ 2^{n(H(x)−x)} with x = 1/(D+1). The largest possible value of H(x)−x is about 0.585, reached at x = 1/3, which would require c_r ≤ about 1.5. But c_r tends to 2 as r grows.

So for general r the Result does not currently follow from known mathematics, and the hypothesis is used substantively. It is not a restatement or a special case of it.

**3. NOVELTY: KNOWN.** This is the classical Erdős–Szemerédi (1978) argument that the sunflower conjecture implies their conjecture: average over intermediate-size sets T, then double count. ALWZ restate it as Theorem 2.3, with a short averaging proof. The submission does the same thing one layer at a time, with explicit binomial bookkeeping. That is a routine variant of a published implication, not a new consequence. The Lean formalisation is clean, but the mathematical content is folklore.

**Verdict:** not worth keeping as a new result. At most it is a formalisation of ES78 Theorem 2.3 in uniform-layer form, and the "not known unconditionally" claim needs correcting.

Searches: "sunflower conjecture implies Erdős–Szemerédi conjecture … double counting"; I also read the arXiv abstract of 2610.26686.

Sources:
- [Bucić–He–Lee, Proof of the Erdős–Szemerédi sunflower conjecture (arXiv 2610.26686)](https://arxiv.org/abs/2610.26686)
- [Alweiss–Lovett–Wu–Zhang, Improved bounds for the sunflower lemma (ECCC 2019/110), Thm 2.3 citing ES78](https://eccc.weizmann.ac.il/report/2019/110/download)
- [Alon–Shpilka–Umans, cap-set ⇒ ES conjecture for r=3](https://eccc.weizmann.ac.il/report/2011/067/download)
- [Naslund–Sawin, Upper bounds for sunflower-free sets](https://cambridge.org/core/services/aop-cambridge-core/content/view/ED7A0DE48541FA919651E4533393CDD8/S2050509417000123a.pdf/upper_bounds_for_sunflowerfree_sets.pdf)
- [Wikipedia: Sunflower (mathematics)](https://en.wikipedia.org/wiki/Sunflower_(mathematics))
- [CWI note on ES sunflower conjecture](https://homepages.cwi.nl/%7Elex/files/ESsunflowerconjectureCarla.pdf)
