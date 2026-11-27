# A twist family of knots with only finitely many knot types has just one

- Hypothesis: #50 Vassiliev invariants classify knots ([file](../../hypotheses/050-vassiliev-invariants-classify-knots.md), [Lean](../../formal/H050.lean))
- Date: 2026-11-27
- Status: REJECTED
- Lean: [050-a-twist-family-of-knots-with-only-finitely-many-knot-types-h-try2.lean](050-a-twist-family-of-knots-with-only-finitely-many-knot-types-h-try2.lean)

## Result

Take a knot given as the closure of an `n`-strand braid word `w`, and pick two adjacent strands `i` and `i+1`. For each `k`, let `K_k` be the closure of `w · σ_i^{2k}`. This is `K_0` with `k` extra full twists on those two strands. Every `K_k` is again a knot.

**Result.** Suppose there is a bound `M` such that every `K_k` is isotopic to one of `K_0, …, K_{M-1}`. In other words, the family contains only finitely many knot types. Then all the `K_k` are isotopic to each other. So a twist family either contains infinitely many distinct knots or is constant up to isotopy. It cannot cycle through a finite set of two or more knot types.

## How it follows from the hypothesis

1. **The twist family consists of knots** (`knot_twist`). Adding the letters of `σ_i^{2k}` keeps the word valid. Their strand permutation is `swap^(2k) = 1`, so `w·σ_i^{2k}` has the same permutation as `w`, and its closure has one component.
2. **A test braid with crossings to flip.** Fix `k` and an order `m`, and let `N = m+1`. Put `W = σ_i^{-N} · σ_i^{N+2k} · w`. It is a knot word with the same permutation as `w` (`bigW`, `hWp`).
3. **Computing the resolutions** (`flip_eq`, `iso_X`, `count_eq`). Let `T` be a subset of the first `N` positions. Changing the crossings in `T` gives a word whose leading block is a mixed `σ_i^{±1}` word with `|T|` positive letters. Repeated free cancellation reduces this to `σ_i^{2|T|+2k} · w`. One cyclic rotation turns that into `w · σ_i^{2(k+|T|)}`, which is `K_{k+|T|}`. So for any invariant `v`, the value of `v` on the resolution at `T` equals `f(k+|T|)`, where `f(j) = v(K_j)`.
4. **Finite type invariants are polynomial along twist families** (`altsum_eq`, `hE`). Write `E f (k) = f k − f (k+1)`. Induction over the subsets of `{0,…,N−1}` gives `∑_T (−1)^{|T|} f(k+|T|) = (E^[N] f)(k)`. If `v` has order `≤ m`, the left side is the defining alternating sum of `v` over `N = m+1` crossings, so it is zero. Hence `E^[m+1] f = 0` everywhere.
5. **Finitely many types means finitely many values.** By the finiteness assumption and isotopy invariance, `f` only takes values in `{f(0),…,f(M−1)}`.
6. **A function with a vanishing iterated difference and finitely many values is constant** (`step_const`). The proof is by induction on the order. `E f` also has finite range, so by induction `E f` is a constant `c`. Then `f(k) = f(0) − k c`. If `c ≠ 0`, `f` is injective on ℕ and its range is infinite, a contradiction. So `c = 0`.
7. **Applying the hypothesis.** By step 6, every finite type invariant takes the same value on all `K_k`. The hypothesis then gives `K_k ≅ K_l` for every pair `k, l`.

## Why the hypothesis is needed

The hypothesis is used on an arbitrary pair of knots `K_k, K_l`, neither of which is known to be trivial. It is not only used in the unknot case.

Steps 1 to 6 hold without any assumption. Together they show that every finite type invariant is a polynomial in the twist parameter, and so it is constant on a family that has only finitely many knot types. The only step from "all finite type invariants agree" to "isotopic" is the hypothesis.

Without the hypothesis, the finiteness assumption gives isotopies between some members of the family and nothing about the rest. Showing that the remaining members are isotopic would need a classification of twist families, which needs 3-manifold topology. None of that is available from the Markov-move setup or from Mathlib.

```lean
/-- The twist family: `k` extra full twists `σ_i^{2k}` appended to the braid word `w`. -/
def twistFamily (n : ℕ) (w : BWord) (i k : ℕ) : ℕ × BWord :=
  (n, w ++ List.replicate (2 * k) (i, true))

/-- If a twist family of knots realises only finitely many knot types, all its members
are isotopic. -/
def Result : Prop :=
  ∀ (n : ℕ) (w : BWord) (i : ℕ), IsKnotWord (n, w) → i + 1 < n →
    (∃ M : ℕ, ∀ k, ∃ j < M, Isotopic (twistFamily n w i k) (twistFamily n w i j)) →
    ∀ k l, Isotopic (twistFamily n w i k) (twistFamily n w i l)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**Match.** The English says that if the twist family K_k = closure of w·σ_i^{2k} has finitely many knot types, then all its members are isotopic. That is exactly what `Result` states. The `∃ M, ∀ k, ∃ j < M` clause is the "finitely many types" condition, and the conclusion is pairwise isotopy. The English claims nothing more.

**From the wild part.** No. The Result follows from known 3-manifold topology, and when the knots are real ones it holds vacuously:

- σ_i^{2k} adds k full twists along an unknotted circle C that goes around the two parallel, same-direction strands i and i+1. So lk(C, K) = ±2 ≠ 0.
- Kouno–Motegi–Shibuya (*Twisting and knot types*, J. Math. Soc. Japan 44, 1992) showed that twisting a knot K along an unknotted circle C disjoint from it gives infinitely many knot types, unless C bounds a disk meeting K in at most one point. I'm citing this from memory; the search below did not bring up the paper.
- A disk meeting K at most once forces |lk| ≤ 1, which is impossible when the linking number is 2. So every such twist family has infinitely many types.
- That means the Result's premise never holds for actual knots, and the Result is true unconditionally.

The claim in the write-up that classifying twist families "needs 3-manifold topology", and so needs the hypothesis, is the weak spot: that 3-manifold topology already exists in the literature. The hypothesis does work in the Lean proof, but only inside the formal Markov-move model, where the KMS theorem hasn't been formalised. The proof is also a standard observation: finite type invariants are polynomial in the twist parameter (a well-known fact in Vassiliev theory), and a polynomial with finite range is constant. The hypothesis only supplies the last step, "all invariants agree ⇒ isotopic". The output is a known, effectively vacuous fact, so this isn't worth keeping.

**Modelling caveat (not checked further).** `Step.braid` only has the all-positive braid relation, and `stab` only appends σ_{n−1}^{±1} at the end. Whether `EqvGen Step` really equals Markov equivalence is asserted in a docstring, not proved. This doesn't change the verdict.

**Searches.** I ran one search, for Kouno–Motegi–Shibuya "Twisting and knot types". It did not return the paper or its exact statement, so the KMS statement above is unconfirmed. The results did show this is an established line of work:
- [Ikeda, Tokyo J. Math. 1993](https://projecteuclid.org/euclid.tjm/1270128987) cites KMS: twisting along solid tori changes the knot type.
- [Motegi, arXiv:1405.6487](https://arxiv.org/abs/1405.6487) describes the twist family {K_n} construction.
- [Twisted unknots, Aït-Nouh–Matignon–Motegi](https://math.utep.edu/faculty/manouh/twisted_unknots.pdf)
- [Yasuhara, arXiv math/0102208](https://arxiv.org/pdf/math/0102208)
