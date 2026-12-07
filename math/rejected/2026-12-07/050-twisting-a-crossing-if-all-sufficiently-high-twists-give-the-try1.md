# Twisting a crossing: if all sufficiently high twists give the same knot, then every twist gives that knot

- Hypothesis: #50 Vassiliev invariants classify knots ([file](../../hypotheses/050-vassiliev-invariants-classify-knots.md), [Lean](../../formal/H050.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [050-twisting-a-crossing-if-all-sufficiently-high-twists-give-the-try1.lean](050-twisting-a-crossing-if-all-sufficiently-high-twists-give-the-try1.lean)

## Result

Take a knot given as a closed braid on `n` strands whose word starts with a positive crossing σ_i, followed by a word `c`. Replace that crossing by σ_i^(2k+1), which adds k full twists at that crossing, and call the result W_k. The closure is cyclic, so any crossing of any braid word can be moved to the front by conjugation.

Claim: if there is a K such that W_k is isotopic to W_K for every k ≥ K, then W_k is isotopic to W_K for every k. So a twist family that is eventually constant was constant from the start, including the original knot W_0.

## How it follows from the hypothesis

1. **Knot words.** Every W_k is a knot word. Its strand permutation is `swap(i,i+1)^(2k+1) · perm(c) = swap(i,i+1) · perm(c)`, which is the same as for W_0, and validity carries over. A crossing change keeps the first coordinates of every letter, so it keeps validity and the strand permutation. This gives `twist_knot`, `knot_of_perm`, `flipF_fst` and `strandPerm_eq_of_fst`.
2. **Reduction lemma (`core`).** Take the word σ_i^(L+M) c, with prefix a, and flip any set of crossings among its first L letters, where L ≤ M. The result is Markov equivalent to a σ_i^(L+M−2t) c, where t is the number of flipped letters. The proof is by induction on L. At each step a flipped letter σ_i⁻¹ meets the next σ_i and is removed by free cancellation.
3. **Cube terms (`cube_term`).** Use step 2 with L = m+1 and T ⊆ {0,…,m} on W_b, where m+1 ≤ b. Flipping the crossings in T gives a knot isotopic to W_(b−|T|). So for any knot invariant v, the value v(flip_T W_b) equals v(W_(b−|T|)).
4. **Fix a finite type invariant.** Let v be finite type of order m. By the hypothesis, it is enough to show v(W_j) = v(W_K) for all j. Write `IsFiniteType` for v at base W_(j+m+1) and at base W_(K+m+1), both with S = {0,…,m}, and subtract the two vanishing alternating sums.
5. **Downward induction (`key`).** The induction is on the distance below K. For T ≠ S we have |T| ≤ m. The two cube terms are then v(W_(j+m+1−|T|)) and v(W_(K+m+1−|T|)). The first index lies above j, so the induction hypothesis makes it equal to v(W_K). The second index is at least K, so the stabilisation premise makes it equal to v(W_K). Every T ≠ S therefore contributes zero (`Finset.sum_eq_single`). The term for T = S is left: (−1)^(m+1)·(v(W_j) − v(W_K)) = 0, so v(W_j) = v(W_K).
6. **Conclusion.** Every finite type invariant agrees on W_k and W_K, so the hypothesis gives that W_k and W_K are isotopic.

## Why the hypothesis is needed

Without it, the claim says that an eventually stable twist sequence is constant. Proving that directly needs real 3-manifold topology, such as results about twisting along crossing circles. Moves on braid words cannot easily produce it, because the premise only gives isotopies for large k and nothing would carry them down to small k. Finite type invariants supply the missing step: along a twist family they satisfy a finite-difference recursion, which can be solved downward. The hypothesis then turns agreement of all these invariants into an isotopy.

```lean
/-- The knot obtained by replacing the leading crossing `σ_i` of `σ_i c` by `σ_i^(2k+1)`,
i.e. by adding `k` full twists at that crossing. -/
def twist (n i : ℕ) (c : BWord) (k : ℕ) : ℕ × BWord :=
  (n, List.replicate (2 * k + 1) (i, true) ++ c)

/-- If all sufficiently high twists of a crossing give one and the same knot, then
every twist (including the original knot) gives that knot. -/
def Result : Prop :=
  ∀ (n i : ℕ) (c : BWord) (K : ℕ), IsKnotWord (twist n i c 0) →
    (∀ k, K ≤ k → Isotopic (twist n i c k) (twist n i c K)) →
    ∀ k, Isotopic (twist n i c k) (twist n i c K)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English statement says what `Result` says. Fix a positive leading crossing σ_i of a closed-braid knot and let W_k = σ_i^(2k+1)·c. If W_k is Markov-equivalent to W_K for every k ≥ K, then W_k is Markov-equivalent to W_K for every k. It claims nothing beyond that. In this model `Isotopic` means Markov equivalence, and by Alexander and Markov that is oriented knot isotopy.

- **The result is already known without the hypothesis.** W_k is the twist family you get by doing −1/k surgery on the crossing circle C of the chosen crossing. C is unknotted and has linking number 0 with the knot. Kouno, Motegi and Shibuya ("Twisting and knot types", J. Math. Soc. Japan, 1992) showed that in a non-trivial twist family the knots take infinitely many types, and in fact their crossing numbers grow without bound. Baker and Motegi (arXiv:2404.05308) cite that result in exactly this form.
  - If the family is eventually constant, only finitely many knot types appear, so the family must be trivial. Since the linking number is 0, that means C bounds a disk disjoint from the knot, which makes every W_k isotopic to W_0. That is the conclusion of `Result`.
  - The "Why the hypothesis is needed" section says this "needs real 3-manifold topology". That is true, but that topology exists and is about 30 years old. The finite-type-invariants hypothesis is only a shortcut to a known theorem.

- **The use of the hypothesis is routine.** On a twist family, a finite type invariant of order ≤ m is a polynomial of degree ≤ m in the twist parameter k. That is standard (Stanford; Trapp, "Twist sequences and Vassiliev invariants", 1994). The cube-sum argument in the proof is the finite-difference form of that fact. A polynomial that is eventually constant is constant, so every finite type invariant agrees on all the W_k. That step is known and easy. The only thing the wild hypothesis adds is the final step from "all Vassiliev invariants agree" to "isotopic", and here that step is a special case that is already proven unconditionally.

- **Verdict.** It is a restated special case of known knot theory, and the hypothesis is used as a crutch for a theorem that is already proven. Not worth keeping.

- **Searches.** One web search: "Kouno Motegi Shibuya twisting crossing circle knots K_n mutually distinct unless crossing circle bounds disk". It did not return the KMS paper itself. It did return Baker–Motegi, which states the unbounded-crossing-number consequence of KMS. The bibliographic details for KMS and Trapp above come from memory and were not checked online.

Sources:
- [Baker–Motegi, arXiv:2404.05308 (html)](https://arxiv.org/html/2404.05308v1)
- [Baker–Motegi, arXiv:2404.05308 (pdf)](https://www.arxiv.org/pdf/2404.05308)
- [Finite type invariant, Wikipedia](https://en.wikipedia.org/wiki/Finite_type_invariant)
