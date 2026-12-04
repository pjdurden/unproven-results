# Periodic full twisting of a knot does not change its type

- Hypothesis: #50 Vassiliev invariants classify knots ([file](../../hypotheses/050-vassiliev-invariants-classify-knots.md), [Lean](../../formal/H050.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [050-periodic-full-twisting-of-a-knot-does-not-change-its-type-try1.lean](050-periodic-full-twisting-of-a-knot-does-not-change-its-type-try1.lean)

## Result

Take a knot presented as the closure of an n-strand braid word u. Let K_k be the closure of σ_i^{2k}·u. This adds k full twists between strands i and i+1. Suppose the sequence of knot types is periodic: for some p > 0, K_k is isotopic to K_{k+p} for every k. Then every K_k is isotopic to the original knot K_0.

## How it follows from the hypothesis

1. **Every K_k is a knot.** The strand permutation depends only on the generator indices. Adding an even number of copies of one transposition at the front leaves it unchanged. So validity and the one-component condition carry over from u. The same argument covers every word below, including every word with some crossings flipped (`strandPerm_fst`, `knot_of_fst`, `flipAt_fst`, `W_fst`).
2. **The test word.** For r = m+1 let W = σ_i^{-r}·σ_i^{r+2k}·u, and let S be the first r positions. Flipping a subset T of S gives the word (letters σ_i^{±1} with exactly |T| positive) σ_i^{r+2k} u (`flip_eq`, `tcount_card`).
3. **Free reduction.** Take a block of letters that all have index i, followed by enough copies of σ_i. Cancellations alone reduce it to σ_i^{c+2·(#positive)−length} (`red`). So the flipped word is isotopic to σ_i^{2(k+|T|)} u, which is K_{k+|T|} (`flip_iso`).
4. **A difference equation.** Let v be a finite type invariant of order m and set f(k) = v(K_k). By step 3, the defining condition of order m becomes Σ_{T⊆{0..m}} (−1)^{|T|} f(k+|T|) = 0 for every k.
5. **Peeling off one position.** Remove one element from the index set. The sum then equals minus the same sum, one size smaller, applied to the difference f(k+1) − f(k) (`rec_sum`).
6. **Periodic plus finite order means constant.** This goes by induction on m. The difference g = Δf is periodic and satisfies the equation of order m−1, so by induction g is constant; call it c. Then f(k) = f(0) + k·c. Periodicity gives p·c = 0, so c = 0 (`periodic_const`).
7. **Conclusion.** So v(K_k) = v(K_0) for every finite type invariant v. The Hypothesis then gives that K_0 and K_k are isotopic.

## Why the hypothesis is needed

Steps 1 to 6 use only the Markov moves and no other knot theory. All they show is that every finite type invariant is constant along a periodic twist family. The step from "all Vassiliev invariants agree" to "the knots are isotopic" is exactly the wild claim. Without it, the Result says that periodic twisting keeps the knot type fixed. A direct proof of that would need hard 3-manifold topology, and neither Mathlib nor the elementary braid moves provide it.

```lean
/-- `k` full twists `σ_i^{2k}` on strands `i, i+1`. -/
def twist (i k : ℕ) : BWord := List.replicate (2 * k) (i, true)

/-- If adding full twists between two adjacent strands of a knot is periodic up to
isotopy, then the twists never change the knot type. -/
def Result : Prop :=
  ∀ (n i : ℕ) (u : BWord) (p : ℕ), IsKnotWord (n, u) → i + 1 < n → 0 < p →
    (∀ k, Isotopic (n, twist i k ++ u) (n, twist i (k + p) ++ u)) →
    ∀ k, Isotopic (n, u) (n, twist i k ++ u)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English statement says what `Result` says. Write K_k for the closure of σ_i^{2k}·u, where u is a knot word on n strands and i+1 < n. If K_k ≅ K_{k+p} for all k ≥ 0 with p > 0, then K_k ≅ K_0 for every k. It claims nothing beyond that.

- **Not from the wild part: the result already follows from known mathematics.** Adding σ_i^{2k} is the same as twisting K k times along an unknotted circle c that goes around strands i and i+1 of the closed braid. Both strands run the same way, so c has linking number (and winding number) 2 with K. Known results on twisting say this family cannot be periodic:
  - Kouno–Motegi–Shibuya (Mathieu's twisting problem; "Twisting and knot types", 1992) show that twisting along a circle that is not split from K and not a meridian gives infinitely many knot types. I could not get the exact statement from the sources I found, so treat this as a supporting citation.
  - arXiv 2504.03867, Cor. 1.9: for a twist family with winding number ω, the unknotting numbers u(K_n) stay bounded if and only if ω ≤ 1. Here ω = 2, so u(K_n) → ∞, and the family contains infinitely many knot types.

  So the assumption that the family is periodic can never hold for these braids, and `Result` is vacuously true by known 3-manifold and knot theory. Even if it were not vacuous, the result would say Vassiliev invariants separate knots in one specific twist family, which is just a special case of the Hypothesis. The steps that are new (finite-type invariants grow polynomially along a twist sequence, so a periodic one is constant) are a standard known fact (Trapp, "Twist sequences and Vassiliev invariants"; Stanford). After that, the Hypothesis is only applied directly to the conclusion.

- **The write-up's "Why the hypothesis is needed" section is wrong.** It says a direct proof would need hard 3-manifold topology that isn't available. That topology exists in the literature: the premise is known to be false, so the result holds outright.

- **Searches:** "Kouno Motegi Shibuya twisting and knot types"; "twisting unknotted circle linking number mutually distinct knots".

- **Sources:**
  - [Ikeda, Tokyo J. Math (cites Kouno–Motegi–Shibuya)](https://projecteuclid.org/euclid.tjm/1270128987)
  - [Motegi, Primeness of twisted knots](https://www.ams.org/proc/1993-119-03/S0002-9939-1993-1181171-5/)
  - [Asymptotic behavior of unknotting numbers, arXiv 2504.03867](https://arxiv.org/html/2504.03867v1)
  - [L-space surgery and twisting operation, arXiv 1405.6487](https://arxiv.org/pdf/1405.6487)
  - [Twisted unknots](https://math.utep.edu/faculty/manouh/twisted_unknots.pdf)

**Verdict:** not worth keeping.
