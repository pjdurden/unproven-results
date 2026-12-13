# If F4 is the last Fermat prime, then for n > 4 no natural number a makes F_n divide a^((F_n − 1)/2) + 1

- Hypothesis: #16 F4 is the last Fermat prime ([file](../../hypotheses/016-f4-is-the-last-fermat-prime.md), [Lean](../../formal/H016.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [016-if-f4-is-the-last-fermat-prime-then-for-n-4-no-natural-numbe-try2.lean](016-if-f4-is-the-last-fermat-prime-then-for-n-4-no-natural-numbe-try2.lean)

## Result

Write F_n = 2^(2^n) + 1 and assume the hypothesis. Then for every n > 4 and every natural number a, F_n does **not** divide a^(2^(2^n − 1)) + 1. Equivalently, no residue a satisfies a^((F_n − 1)/2) ≡ −1 (mod F_n). Pépin's test usually uses base 3. Here it fails for every base. It also fails for every integer a, because a can be reduced mod F_n first.

## How it follows from the hypothesis

1. Fix k = 2^n ≥ 1 and set p = 2^k + 1. Then p − 1 = 2^k = 2^(k−1)·2, and p > 2.
2. Suppose p divides a^(2^(k−1)) + 1. Cast this into ZMod p. The cast of a^(2^(k−1)) + 1 is 0, so (a mod p)^(2^(k−1)) = −1.
3. Squaring both sides gives a^(p−1) = (−1)^2 = 1 in ZMod p.
4. The only prime q dividing p − 1 = 2^k is q = 2. For q = 2 we get a^((p−1)/2) = a^(2^(k−1)) = −1. Also −1 ≠ 1 in ZMod p: otherwise p would divide 2, which is impossible because p > 2.
5. Lucas's primality test (Mathlib's `lucas_primality`) now shows that p is prime, because a has order exactly p − 1 in (ZMod p)ˣ.
6. For n > 4 the hypothesis says F_n is not prime. This contradicts step 5, so the divisibility in step 2 cannot happen.

## Why the hypothesis is needed

The Result is equivalent to the hypothesis, and `reverse` proves the converse direction in Lean. Suppose F_n were prime for some n > 4. F_n is odd, so ZMod F_n is a field whose characteristic is not 2, and it therefore contains a non-square y. Euler's criterion gives y^(F_n / 2) = −1. Since F_n / 2 = 2^(2^n − 1), the natural number a = y.val satisfies F_n ∣ a^(2^(2^n − 1)) + 1, which contradicts the Result.

So a direct proof of the Result would settle the open question of whether F4 is the last Fermat prime. The hypothesis is exactly what rules out a residue of full order 2^(2^n) modulo F_n, and only that rules out such an a.

```lean
/-- For every `n > 4` and every natural number `a`, the Fermat number `2^(2^n) + 1`
does not divide `a^(2^(2^n - 1)) + 1`: no base passes Pépin's `-1` test. -/
def Result : Prop :=
  ∀ n : ℕ, 4 < n → ∀ a : ℕ, ¬ (2 ^ (2 ^ n) + 1 ∣ a ^ (2 ^ (2 ^ n - 1)) + 1)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: The English claim says the same thing as Result: for every n > 4 and every natural a, F_n ∤ a^((F_n−1)/2) + 1, where (F_n−1)/2 = 2^(2^n−1). The extra remarks about integer a (reduce mod F_n first) and about Pépin's base 3 are commentary, not added content. So MATCH is fine. FROM_WILD fails because Result just restates the hypothesis. The write-up says so itself: Result is *equivalent* to the hypothesis, and Lean proves both directions. The forward direction is Lucas's primality test with p − 1 = 2^k, so the only prime to check is q = 2. The reverse direction is Euler's criterion applied to a quadratic non-residue. Together these are the standard Pépin/Proth equivalence: F_n is prime iff some a satisfies a^((F_n−1)/2) ≡ −1 (mod F_n). This has been known since Pépin (1877). Taking the contrapositive of a classical "iff" and quantifying over every base adds no mathematical content. Nothing here depends on the hypothesis in a new way. Result is just the hypothesis rewritten as a negated primality certificate. Searched "Pépin's test Fermat number prime iff a^((F_n-1)/2) ≡ -1 mod F_n". Sources confirm the criterion, including the general form for any base k with Jacobi symbol (k|F_n) = −1 and the identification with Euler's criterion: [Wikipedia – Pépin's test](https://en.wikipedia.org/wiki/P%C3%A9pin%27s_test), [MathWorld – Pépin's Test](https://mathworld.wolfram.com:443/PepinsTest.html), [Prime Pages – Pepin's test](https://primes.utm.edu/glossary/xpage/PepinsTest.html), [Wikipedia – Fermat number](https://Www.Wikipedia.org/wiki/Fermat_prime), [arXiv 2604.25973](https://arxiv.org/pdf/2604.25973). Verdict: not worth keeping. It's a tautological reformulation of a well-known theorem.
