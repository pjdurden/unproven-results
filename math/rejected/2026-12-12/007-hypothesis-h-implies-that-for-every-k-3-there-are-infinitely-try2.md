# Hypothesis H implies that for every k ≥ 3 there are infinitely many Carmichael numbers with exactly k prime factors

- Hypothesis: #7 Schinzel's hypothesis H ([file](../../hypotheses/007-schinzel-s-hypothesis-h.md), [Lean](../../formal/H007.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [007-hypothesis-h-implies-that-for-every-k-3-there-are-infinitely-try2.lean](007-hypothesis-h-implies-that-for-every-k-3-there-are-infinitely-try2.lean)

## Result
For every k ≥ 3 there are infinitely many Carmichael numbers that are products of exactly k distinct primes. Here a Carmichael number is a composite N > 1 with a^N ≡ a (mod N) for every a. Infinitely many Carmichael numbers are known to exist unconditionally. For each fixed number of prime factors, even k = 3, whether infinitely many exist is open.

## How it follows from the hypothesis
1. Fix multipliers a_0 = 1, a_1 = 2 and a_{j+2} = 3·2^j. Write k = m + 2 with m ≥ 1. The first k multipliers are strictly increasing. Their sum is s = 3·2^m, and each one divides s.
2. For i < k take the linear polynomial f_i(X) = s·a_i·X + 1. It has degree 1 and constant term 1, so it is irreducible in ℤ[X]: in any factorization one factor is a constant, and that constant divides the constant term 1. Its leading coefficient is positive.
3. Every f_i equals 1 at X = 0, so the product of the f_i is 1 at X = 0. So no prime is a fixed divisor of the product. Hypothesis H then gives infinitely many n at which every q_i = s·n·a_i + 1 is prime.
4. Let N = ∏ q_i and M = s·n. By induction, ∏(1 + M c_i) = 1 + M·Σc_i + M²·B for some B. With c_i = a_i and Σa_i = s this becomes N = s·n·(s + s·n·B) + 1.
5. Since a_i divides s, q_i − 1 = s·n·a_i divides N − 1.
6. Korselt's criterion, sufficient direction: for each prime q_i, Fermat's little theorem in ZMod q_i together with (q_i − 1) | (N − 1) gives a^N ≡ a (mod q_i). The q_i are pairwise distinct primes, so the Chinese remainder theorem combines these congruences one prime at a time into a^N ≡ a (mod N).
7. For n ≥ 1 the q_i are distinct, so N is a product of exactly k distinct primes. N is composite because q_0 and q_1 are different primes that both divide it.
8. N ≥ q_0 > n. Since n can be taken arbitrarily large, the set of such N has no upper bound, so it is infinite.

## Why the hypothesis is needed
Steps 4 to 8 turn k simultaneous primes into a Carmichael number with k prime factors. They only work once infinitely many n make all of the s·n·a_i + 1 prime at the same time, and no known result short of a prime-tuple statement gives that. The known unconditional proof that there are infinitely many Carmichael numbers produces numbers whose count of prime factors grows without bound. It says nothing about any fixed k, and the fixed-k statement is open for every k ≥ 3. The argument also calls the hypothesis once for each k, on a family of polynomials that depends on k. So it uses the general statement, not one fixed tuple.

```lean
/-- `N` is a Carmichael number: composite, and `a ^ N ≡ a (mod N)` for every natural `a`. -/
def IsCarmichael (N : ℕ) : Prop :=
  1 < N ∧ ¬ N.Prime ∧ ∀ a : ℕ, a ^ N ≡ a [MOD N]

/-- For every `k ≥ 3` there are infinitely many Carmichael numbers that are a product of
exactly `k` distinct primes. -/
def Result : Prop :=
  ∀ k : ℕ, 3 ≤ k →
    Set.Infinite {N : ℕ | IsCarmichael N ∧
      ∃ ps : Finset ℕ, ps.card = k ∧ (∀ p ∈ ps, p.Prime) ∧ N = ∏ p ∈ ps, p}
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: KNOWN
NOTES:
- **Match.** `IsCarmichael` is the usual definition: N > 1, N not prime, and a^N ≡ a (mod N) for every a. `Result` asks for infinitely many Carmichael numbers that are products of exactly k distinct primes, for each k ≥ 3. The English body says the same thing. The title says "exactly k prime factors". That is the same claim, because Carmichael numbers are squarefree. The English does not claim more than `Result`.
- **From the wild part.** The argument applies H to k linear polynomials sᵃᵢX + 1. That is the linear case of H, Dickson's prime k-tuples conjecture, which is still open and is the real content here. H is not used as decoration. `Result` is not a restatement or special case of H. It also does not follow from known mathematics. Alford–Granville–Pomerance give infinitely many Carmichael numbers, but with no fixed number of prime factors. Larsen and Wright show that, for every large enough R, at least one Carmichael number has exactly R prime factors. That is existence, not infinitely many, so it does not give `Result`. For each fixed R ≥ 3, whether infinitely many exist is open. Granville–Pomerance conjecture C_R(x) = x^{1/R+o(1)}.
- **Novelty.** This is a known conditional result. Chernick showed in 1939 that Dickson's k-tuples conjecture implies infinitely many Carmichael numbers with exactly R prime factors for every R ≥ 3. His 3-factor example is (6z+1)(12z+1)(18z+1). The multipliers here (1, 2, 3·2^j, each dividing their sum s) are his "universal forms" construction, or a close variant of it. The Lean formalization is sound, but there is nothing new in the mathematics. It is a correct formalization of an 85-year-old folklore implication. Keep it only as a formalization exercise, not as a result.
- Search: "Chernick Carmichael numbers exactly k prime factors infinitely many conditional Dickson conjecture".
- Sources:
  - [Wright, Carmichael Numbers with Prime Numbers of Prime Factors (arXiv 2206.07254)](https://arxiv.org/html/2206.07254v2), states Chernick's conditional result
  - [Larsen/Wright-type: Carmichael Numbers with a Specified Number of Prime Factors (arXiv 2510.16632)](https://arxiv.org/html/2510.16632v1)
  - [Pomerance, paper125](https://math.dartmouth.edu/%7Ecarlp/PDF/paper125.pdf)
  - [Factors of Carmichael numbers and a weak k-tuples conjecture (J. Aust. Math. Soc.)](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/A5DC3C2406DD308EB03A7F796EEA8F30/S1446788715000427a.pdf/factors_of_carmichael_numbers_and_a_weak_ktuples_conjecture.pdf)
