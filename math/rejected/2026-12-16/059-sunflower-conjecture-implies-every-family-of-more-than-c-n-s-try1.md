# Sunflower conjecture implies every family of more than c^n subsets of [n], with c < 2, contains an r-petal sunflower

- Hypothesis: #59 Sunflower conjecture ([file](../../hypotheses/059-sunflower-conjecture.md), [Lean](../../formal/H059.lean))
- Date: 2026-12-16
- Status: REJECTED
- Lean: [059-sunflower-conjecture-implies-every-family-of-more-than-c-n-s-try1.lean](059-sunflower-conjecture-implies-every-family-of-more-than-c-n-s-try1.lean)

## Result

For every r there are a real c with 1 < c < 2 and a threshold N such that for all n ≥ N, every family of more than c^n subsets of {0, ..., n-1} contains r distinct sets forming a sunflower.

The sets may have any sizes. A family avoiding r-sunflowers is therefore an exponentially small fraction of the whole power set. This is the Erdős–Szemerédi form of the sunflower problem, for all r at once.

## How it follows from the hypothesis

1. Fix r, take C from the hypothesis, and put D = C + 1. Let F be a family of subsets of [n] with no r-sunflower, let k satisfy 12Dk ≤ n, and put m = 2Dk.
2. (Links) For T ⊆ [n], consider the members A of F with T ⊆ A and |A \ T| = k. The sets A \ T are distinct k-sets. If there were more than D^k of them, the hypothesis would give a sunflower among them. Adding T back to each petal gives a sunflower in F with kernel Y ∪ T, a contradiction. So each T has at most D^k such A.
3. (Double counting) Count pairs (T, A) with A in F, |A| > m, T ⊆ A and |A \ T| = k. Each A lies in at least binom(m, k) pairs and each T in at most D^k. Hence (number of large A) · binom(m, k) ≤ 2^n · D^k.
4. (Binomial bound) By induction, binom(ak, k) ≥ a^k. With a = 2D, the factor D^k cancels, so the number of large A is at most 2^n / 2^k.
5. (Small sets) From the sum of 2^(n-|A|) over all A ⊆ [n] being 3^n, the number of A with |A| ≤ m is at most 3^n / 2^(n-m). Since 4(m+k) ≤ n and 3^4 · 2 ≤ 4^4, this is also at most 2^n / 2^k.
6. So |F| · 2^k ≤ 2 · 2^n whenever 12Dk ≤ n.
7. (Choice of c) Let M = 24D, q = floor(n/M), k = q + 2 and c = 2(1 - 1/(2M)). For n ≥ 2M we have q ≥ 2, so 12Dk ≤ n. Bernoulli's inequality gives (1 - 1/(2M))^M ≥ 1/2, hence c^n · 2^k ≥ 2 · 2^n. Therefore |F| ≤ c^n.

## Why the hypothesis is needed

Step 4 works because the bound for k-sets is a single exponential C^k with C independent of k. The gain binom(m, k) ≥ (m/k)^k beats C^k at a fixed ratio m/k = 2D, which lets k be a fixed proportion of n. With a bound such as k! · (r-1)^k, or (K log k)^k, the ratio m/k would have to grow with k. Then k would be a vanishing proportion of n, and the argument would give only 2^(n - o(n)), not c^n with c < 2.

The case r = 3 is known unconditionally by the polynomial method. The statement here covers every r, and for general r it is regarded as open.

```lean
/-- For each `r` there is `c < 2` such that, for all large `n`, every family of
more than `c ^ n` subsets of `{0, ..., n-1}` (of arbitrary sizes) contains
`r` distinct sets forming a sunflower. -/
def Result : Prop :=
  ∀ r : ℕ, ∃ c : ℝ, 1 < c ∧ c < 2 ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ F : Finset (Finset ℕ), (∀ A ∈ F, A ⊆ Finset.range n) →
      c ^ n < (F.card : ℝ) →
        ∃ S : Finset (Finset ℕ), S ⊆ F ∧ S.card = r ∧ IsSunflowerFamily S
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN

NOTES:

**Verdict: not worth keeping.** The implication is classical, and its conclusion now has an unconditional proof.

**1. MATCH**
- The "Result" section says what the Lean says: for each r there are c in (1,2) and N such that, for n ≥ N, any family of more than c^n subsets of {0,…,n-1} contains r distinct sets forming a sunflower.
- The one-line title omits "for all large n" and that c depends on r, but the body states both. This is a minor fault.
- The cases r ≤ 2 are trivially true and do no harm.
- The closing remark that general r "is regarded as open" is not part of Result, and it is out of date (see point 2).

**2. FROM_WILD**
- In the argument as written, the hypothesis is used properly. The single-exponential bound C^k, with C independent of k, is what allows k to be a fixed proportion of n. The use is not decorative.
- However, the truth of Result no longer rests on the hypothesis. Bucić, He and Lee, "Proof of the Erdős-Szemerédi sunflower conjecture" (arXiv 2610.26686, 19 Oct 2026), prove that for every k ≥ 3 and n ≥ 1, a family of subsets of [n] with no k-sunflower has size at most 3(2 − 1/(16k³))^n.
- That gives Result directly: take any c strictly between 2 − 1/(16r³) and 2, and n large enough to absorb the factor 3. The cases r ≤ 2 are trivial.
- The proof does not assume Erdős–Rado, and the authors say it was checked in Lean 4. I have not checked it myself. It is a v1 preprint, with no withdrawal shown.
- By your rule, "follows from known mathematics" means NO.
- The case r = 3 was already known from the cap-set work and Naslund–Sawin.

**3. NOVELTY**
- The exact implication is old. The Bucić–He–Lee paper says: "It was mentioned, already in 1971, in [25], that the Erdős–Rado sunflower conjecture implies the Erdős-Szemerédi one." Reference [25] is Erdős, "Topics in combinatorial analysis".
- Gil Kalai's post of 9 Dec 2026 also describes a classical reduction from the Erdős–Rado conjecture to the Erdős–Szemerédi one, and credits it to the original Erdős–Szemerédi paper.

**The hypothesis's "Status: open" also looks out of date**
- Kalai's post and Wikipedia report that an OpenAI preprint, "An exponential bound for sunflowers" (24 Nov 2026), proves the full Erdős–Rado conjecture.
- I did not read that preprint, and Kalai's post does not describe independent verification. The Bucić–He–Lee paper, which predates it, still calls the conjecture open.
- The verdicts above do not depend on this.

**Searches**
- I ran two: one for the Erdős–Rado ⇒ Erdős–Szemerédi implication together with Alon–Shpilka–Umans, and one for a proof of Erdős–Szemerédi for all r.
- Two sources could not be read: erdosproblems.com/857 returned a 403 error, and the text of the Alon–Shpilka–Umans PDF could not be extracted. I do not rely on either.

**Sources**
- [Bucić–He–Lee, abstract](https://arxiv.org/abs/2610.26686)
- [Bucić–He–Lee, full text](https://arxiv.org/html/2610.26686)
- [Gil Kalai's blog, 9 Dec 2026](https://gilkalai.wordpress.com/2026/12/09/the-sunflower-conjecture-matrix-multiplication-factoring-large-girth-graphs-and-a-million-other-things/)
- [Wikipedia: Sunflower (mathematics)](https://en.wikipedia.org/wiki/Sunflower_(mathematics))
- [MathWorld: Erdős–Szemerédi Sunflower Conjecture](https://mathworld.wolfram.com/Erdos-SzemerediSunflowerConjecture.html) (search result only, page not opened)
