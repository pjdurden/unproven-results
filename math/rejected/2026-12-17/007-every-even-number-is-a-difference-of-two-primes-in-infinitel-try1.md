# Every even number is a difference of two primes in infinitely many ways (Polignac)

- Hypothesis: #7 Schinzel's hypothesis H ([file](../../hypotheses/007-schinzel-s-hypothesis-h.md), [Lean](../../formal/H007.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [007-every-even-number-is-a-difference-of-two-primes-in-infinitel-try1.lean](007-every-even-number-is-a-difference-of-two-primes-in-infinitel-try1.lean)

## Result
For every natural number k there are infinitely many primes p such that p + 2k is also prime. In other words, every even number 2k is the difference of two primes in infinitely many ways. This is Polignac's conjecture. Twin primes are only the case k = 1.

## How it follows from the hypothesis
1. Fix k and set c = 2k. Take S = {X, X + c} in ℤ[X].
2. Both polynomials are irreducible, because X + c = X − C(−c) and X − C r is irreducible over a domain. Both have leading coefficient 1, which is positive.
3. Since evaluation commutes with products, if a prime p divides the product evaluated at n, then p divides one of the two factors evaluated at n.
4. Now show the product has no fixed prime divisor. Take any prime p.
   - If p does not divide 1 + 2k, use n = 1. The factor values are 1 and 1 + 2k, and p divides neither.
   - If p divides 1 + 2k, use n = −1. The factor values are −1 and 2k − 1. p cannot divide −1. If p divided 2k − 1, then p would divide (1 + 2k) − (2k − 1) = 2, so p would divide 2k. Then p would divide (1 + 2k) − 2k = 1, which is impossible.
5. Hypothesis H now gives infinitely many n with n and n + 2k both prime. Moving these from ℤ to ℕ with `Nat.prime_iff_prime_int` and a cast identity gives the set in the Result, so that set is infinite.

## Why the hypothesis is needed
Polignac's conjecture is open for every single value of k ≥ 1. The bounded-gap results of Zhang and Maynard show that some even gap occurs infinitely often, but they do not show that any particular even gap does, let alone all of them. So no Mathlib argument can reach this statement without the hypothesis. The hypothesis is used for the whole family of prime pairs at once, and the congruence argument above confirms that it applies to each gap.

```lean
/-- Polignac's conjecture: for every `k`, infinitely many primes `p` have `p + 2k` prime. -/
def Result : Prop :=
  ∀ k : ℕ, Set.Infinite {p : ℕ | p.Prime ∧ (p + 2 * k).Prime}
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match:** The English claim fits the Lean `Result`: for every k, infinitely many primes p have p + 2k prime. One small point: k = 0 is included and is trivially true (it just says there are infinitely many primes). The English "every even number" also covers 0, so this doesn't break the match.
- **From the wild part:** NO. The result only uses Hypothesis H for one pair of linear polynomials, {X, X + 2k}. That is the two-term case of Dickson's prime k-tuples conjecture, which H generalizes. The other steps are routine: the polynomials are irreducible because they are linear and monic, and the check that no prime always divides the product is easy. In effect the result is a restatement of the hypothesis for one family of inputs. Nothing about higher-degree polynomials or a nontrivial combination of conditions is used. The claim that "the hypothesis is used for the whole family at once" is misleading: it is a separate instantiation for each k. The twin prime case (k = 1) is exactly the example Wikipedia gives, and the general k adds nothing. The Result is open on its own, but its truth rests only on a special case of H, so this is a NO.
- **Novelty:** Known. "H implies Polignac" is a textbook corollary, standard folklore since Schinzel and Sierpiński (1958). The search results say directly that Polignac's conjecture follows from Schinzel's hypothesis. The Wikipedia article on H gives the twin prime case with f₁ = x and f₂ = x + 2, and replacing 2 with 2k is immediate. Pintz's survey (arXiv:1305.6289) covers Polignac numbers in this setting. Searches run: the Wikipedia article on H, and "Schinzel hypothesis H implies Polignac conjecture…".
- **Verdict:** Not worth keeping. It is a known special case of H, used in a trivial way.

Sources:
- [Schinzel's hypothesis H – Wikipedia](https://en.wikipedia.org/wiki/Schinzel%27s_hypothesis_H)
- [Prime Pages glossary: hypothesis H](https://primes.utm.edu/glossary/xpage/HypothesisH.html)
- [On a Weakened Form of Polignac Conjecture (arXiv:0904.2525)](https://arxiv.org/pdf/0904.2525)
- [Pintz, Polignac numbers… (arXiv:1305.6289)](https://pdf.arxiv.org/pdf/1305.6289)
- [Notes on Dickson's Conjecture (arXiv:0906.3850)](https://arxiv.org/pdf/0906.3850)
