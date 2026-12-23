# Infinitely many prime exponents p make the Mersenne number 2^p - 1 composite

- Hypothesis: #7 Schinzel's hypothesis H ([file](../../hypotheses/007-schinzel-s-hypothesis-h.md), [Lean](../../formal/H007.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [007-infinitely-many-prime-exponents-p-make-the-mersenne-number-2-try2.lean](007-infinitely-many-prime-exponents-p-make-the-mersenne-number-2-try2.lean)

## Result
There are infinitely many primes p for which 2^p - 1 is not prime.

Whether this holds is an open problem. It has not been proved unconditionally. The derivation below gets it from Hypothesis H. It also shows that for these p, the number 2p + 1 is a proper factor of 2^p - 1.

## How it follows from the hypothesis
1. Apply H to two linear polynomials, f₁ = 4X + 3 and f₂ = 8X + 7. Each has positive leading coefficient. Each is irreducible in ℤ[X], because 1·a + (-1)·b = 1 for its coefficients (4, 3) and (8, 7):
   - That identity shows the polynomial is primitive. If a constant r divides it, then evaluating at 0 and 1 shows r divides a and b, so r divides 1.
   - A degree-1 polynomial over ℚ is irreducible.
   - Gauss's lemma turns these two facts into irreducibility over ℤ.
2. The product has no fixed prime divisor. At n = -1 it equals (-1)(-1) = 1, and no prime divides 1.
3. So H gives an infinite set A of natural numbers n with p = 4n + 3 and q = 8n + 7 = 2p + 1 both prime. For any bound b there is an element of A above b. Otherwise A would sit inside [0, b], which is finite.
4. Fix such an n with n ≥ 1. Then q ≡ 7 (mod 8), so 2 is a square mod q by the second supplementary law of quadratic reciprocity. Write 2 = x² in ZMod q. Then x ≠ 0, since otherwise q would divide 2. Fermat's little theorem gives 2^p = x^(2p) = x^(q-1) = 1 in ZMod q. So q divides 2^p - 1.
5. Induction gives 16n + 8 ≤ 2^(4n+3). So for n ≥ 1, 2^p - 1 > 8n + 7 = q > 1. That makes q a proper divisor of 2^p - 1, so 2^p - 1 is composite.
6. The map n ↦ 4n + 3 sends A into the set in the Result. Since A has elements above every bound, the Result set is not bounded above, so it is infinite.

## Why the hypothesis is needed
Nobody knows how to prove that infinitely many Mersenne numbers with prime exponent are composite. The only known route is the classical Euler–Lagrange argument used above. That argument needs infinitely many Sophie Germain primes p ≡ 3 (mod 4), which is itself open.

H is used here only to supply the infinitely many pairs (4n + 3, 8n + 7). The conclusion about Mersenne numbers is not an instance of H. It needs the arithmetic of 2 mod q: quadratic reciprocity, Fermat's little theorem and a size estimate.

```lean
/-- There are infinitely many primes `p` such that the Mersenne number `2^p - 1` is not prime. -/
def Result : Prop :=
  Set.Infinite {p : ℕ | p.Prime ∧ ¬ (2 ^ p - 1).Prime}
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: KNOWN
NOTES: Verdict: the formal match is exact and the hypothesis really does carry the proof, but the result is a well-known conditional consequence, so it adds nothing new. Not worth keeping.

- **Match:** The English claim and the Lean `Result` say the same thing: infinitely many primes p with 2^p − 1 not prime. The natural-number subtraction in `2 ^ p - 1` is harmless because 2^p ≥ 1. The extra claim in the write-up, that 2p + 1 is a proper factor, is only part of the derivation, not part of the stated result.
- **From the wild part:** Hypothesis H is used only through one instance: the linear pair (4n + 3, 8n + 7). That is Dickson's conjecture for two linear forms, i.e. infinitely many Sophie Germain primes p ≡ 3 (mod 4). That instance is still open and does all the hard work. Everything else is Euler's classical criterion: if p is such a prime, then 2p + 1 divides 2^p − 1. The proof genuinely depends on the open part of H, so this gets a borderline YES. But nothing beyond that one Dickson-type instance is needed, so the full strength of H is much more than the proof uses.
- **Novelty:** This is textbook. Euler's criterion was the first known test showing a Mersenne number with prime exponent is composite. Wikipedia states directly that infinitely many composite Mersenne numbers with prime exponent would follow from infinitely many Sophie Germain primes ≡ 3 (mod 4). The proof here is exactly that classical argument with H dropped in.
- **Search used:** "infinitely many Mersenne numbers composite prime exponent Sophie Germain p ≡ 3 mod 4 Euler 2p+1 divides".
- **Sources:**
  - [Mersenne prime (Wikipedia)](https://en.wikipedia.org/wiki/Mersenne_prime) states that the infinitude question is open and that it would follow from infinitely many Sophie Germain primes ≡ 3 (mod 4).
  - [Safe and Sophie Germain primes (Wikipedia)](https://www.Wikipedia.org/wiki/Safe_prime) gives Euler's criterion that 2p + 1 divides 2^p − 1.
  - [arXiv 1002.3840](https://arxiv.org/pdf/1002.3840) says it is well known that 2p + 1 is the smallest prime divisor of 2^p − 1 for such p.
