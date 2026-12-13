# Integers with k prime factors contain r members whose pairwise gcds are all equal

- Hypothesis: #59 Sunflower conjecture ([file](../../hypotheses/059-sunflower-conjecture.md), [Lean](../../formal/H059.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [059-integers-with-k-prime-factors-contain-r-members-whose-pairwi-try2.lean](059-integers-with-k-prime-factors-contain-r-members-whose-pairwi-try2.lean)

## Result
Fix r. Assume the sunflower conjecture. Then there is a constant C with the following property. Take any finite set of more than C^k positive integers, each with exactly k prime factors counted with multiplicity (Ω(n) = k). It contains r distinct integers whose pairwise greatest common divisors are all the same number.

The integers do not need to be squarefree. So this is a sunflower statement for multisets of primes inside the divisibility lattice, and gcd plays the role of intersection.

## How it follows from the hypothesis
1. **Encoding.** Encode a positive integer n as the finite set E(n) of naturals `Nat.pair p i` with `i < v_p(n)`. Each prime power p^e dividing n becomes e separate tagged points. Membership: m ∈ E(n) exactly when `(unpair m).2 < v_{(unpair m).1}(n)` (`mem_enc`).
2. **Size.** |E(n)| = Σ_p v_p(n) = Ω(n), so integers with Ω(n) = k become k-element sets (`card_enc`).
3. **Intersection is gcd.** For a, b ≠ 0, E(a) ∩ E(b) = E(gcd(a, b)). This holds because v_p(gcd(a, b)) = min(v_p(a), v_p(b)), and i < min(x, y) exactly when i < x and i < y (`enc_inter`).
4. **Injectivity.** E is injective on positive integers. If E(a) = E(b), then for each prime p the conditions i < v_p(a) and i < v_p(b) agree for every i, so v_p(a) = v_p(b). Then a = b by uniqueness of factorization (`enc_inj`).
5. **Applying the hypothesis.** Apply the hypothesis with r to the image family E(F). It is k-uniform and has |F| > C^k members. This gives r distinct sets T ⊆ E(F) with a common pairwise intersection Y.
6. **Pulling back.** Let S be the set of n ∈ F with E(n) ∈ T. By injectivity E maps S onto T bijectively, so |S| = r. For distinct a, b ∈ S, E(gcd(a, b)) = E(a) ∩ E(b) = Y. So any two such pairs give equal encodings of their gcds, and injectivity (gcds of positive numbers are positive) makes the gcds equal.

## Why the hypothesis is needed
Without the conjecture, the best general bounds for finding r members with equal pairwise "meets" grow like k^{(1+o(1))k}. The classical Erdős–Rado argument gives about k!(r-1)^k, and the current best is (O(r log k))^k. The step to a single exponential C^k, independent of how the multiplicities are arranged, is exactly the open content of the conjecture.

The multiplicity encoding (steps 1 to 4) is what carries the single-exponential bound from sets over to arbitrary integers with repeated prime factors. Without it the hypothesis only speaks about squarefree numbers.

```lean
/-- `Ω(n)`: the number of prime factors of `n` counted with multiplicity,
i.e. the sum of the exponents in the prime factorization of `n`. -/
def numPrimeFactors (n : ℕ) : ℕ := n.factorization.sum (fun _ e => e)

/-- Among more than `C ^ k` positive integers with exactly `k` prime factors
(with multiplicity) there are `r` distinct ones whose pairwise gcds coincide. -/
def Result : Prop :=
  ∀ r : ℕ, ∃ C : ℕ, ∀ k : ℕ, ∀ F : Finset ℕ,
    (∀ n ∈ F, 0 < n ∧ numPrimeFactors n = k) → C ^ k < F.card →
      ∃ S : Finset ℕ, S ⊆ F ∧ S.card = r ∧
        ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a ≠ b → c ≠ d →
          Nat.gcd a b = Nat.gcd c d
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English claim is the same as Result. Result says: for every r there is a C such that any finite set of more than C^k positive integers with Ω(n) = k contains r distinct members whose pairwise gcds are all equal. The quantifiers, the use of multiplicity and "pairwise equal gcd" all agree. The small cases r = 0 and r = 1 hold trivially in both versions, so they add no extra claim.
- **From the wild part: NO, because Result is the conjecture restated.** The two statements are equivalent, not one stronger than the other.
  - Result implies the hypothesis. Send a k-set {x₁,…,x_k} ⊆ ℕ to the product of the primes p_{x₁}⋯p_{x_k}. This is injective, the product has Ω = k, and gcd becomes intersection. So the squarefree special case of Result already *is* the Erdős–Rado conjecture.
  - The hypothesis implies Result. This is the proof given: tag each prime p by the pair (p, i) for i < v_p(n). Turning a multiset into a set by tagging copies is a standard bookkeeping trick, not new mathematics.
  - So the hypothesis is not "used" for anything. It is relabelled from sets to integers, with gcd standing for intersection. The "why the hypothesis is needed" section only confirms that Result is as hard as the conjecture, which makes it a restatement. That fails the criterion.
  - The claim that the encoding "carries the bound from sets to integers with repeated prime factors" overstates things. Multisets of size k reduce to k-sets by tagging copies, and that reduction is well known.
- **Novelty.** The gcd form of the sunflower problem is already written down. One paper defines f_r(N) as the largest A ⊆ [N] with no r elements whose pairwise gcds are equal. It also uses this same prime-power-layer encoding S(n), with S(a) ∩ S(b) = S(gcd(a, b)), to reduce the problem to sunflowers: [gcd sunflower obstruction](https://hrishis18.github.io/gcd-sunflower-paper/gcd_sunflower_obstruction.pdf). Its authorship and peer-review status are unclear. Background on the conjecture: [Wikipedia: Sunflower (mathematics)](https://Www.Wikipedia.org/wiki/Delta_lemma), [The Story of Sunflowers](https://arxiv.org/abs/2509.14790).
- **Search used:** "sunflower conjecture integers gcd prime factors equivalent formulation multisets".
- **Verdict:** don't keep it. It is an equivalent reformulation that is already in the literature, not a consequence of the conjecture.
