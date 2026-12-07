# Hypothesis H implies infinitely many n with φ(n) = φ(n+2)

- Hypothesis: #7 Schinzel's hypothesis H ([file](../../hypotheses/007-schinzel-s-hypothesis-h.md), [Lean](../../formal/H007.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [007-hypothesis-h-implies-infinitely-many-n-with-n-n-2-try1.lean](007-hypothesis-h-implies-infinitely-many-n-with-n-n-2-try1.lean)

## Result
There are infinitely many natural numbers n with φ(n) = φ(n + 2), where φ is Euler's totient function. Examples are 4, 7, 8, 10, 26 and 32. No unconditional proof is known that this equation has infinitely many solutions.

## How it follows from the hypothesis
1. Take S = {X, 2X − 1} ⊆ ℤ[X]. These are two different polynomials: at 0 they take the values 0 and −1.
2. Both polynomials are irreducible and have positive leading coefficients.
   - X is prime in ℤ[X].
   - 2X − 1 is primitive, since its constant term is −1. By Gauss's lemma it is irreducible in ℤ[X], because its image in ℚ[X] has degree 1. Its leading coefficient is 2.
3. The product X(2X − 1) has no fixed prime divisor. At n = 1 it equals 1, and no prime divides 1.
4. Hypothesis H therefore gives an infinite set A of naturals n such that n and 2n − 1 are both prime. Removing n = 2 still leaves an infinite set.
5. Take a prime n ≠ 2 such that q = 2n − 1 is also prime. Then q is odd and n is odd. Multiplicativity of φ gives:
   - φ(2q) = φ(2)φ(q) = 2n − 2.
   - 2q + 2 = 4n, and φ(4n) = φ(4)φ(n) = 2(n − 1).
   - So m = 2(2n − 1) satisfies φ(m) = φ(m + 2).
6. The map n ↦ 2(2n − 1) is injective, so the image of the infinite set is infinite. That image lies inside the solution set, so the solution set is infinite.

## Why the hypothesis is needed
The proof needs infinitely many primes p for which 2p − 1 is also prime. This is a Dickson-type prime pair problem, and it is open. Mathlib has no unconditional supply of infinitely many solutions to φ(n) = φ(n + 2). The obvious families do not help. For example, n = 2^k works only when 2^(k−1) + 1 is a Fermat prime, and only finitely many of those are known. Hypothesis H, applied to the pair X and 2X − 1, gives the infinite family of prime pairs, and the totient identity turns each pair into a solution.

```lean
def Result : Prop := Set.Infinite {n : ℕ | Nat.totient n = Nat.totient (n + 2)}
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: KNOWN
NOTES:
- **Match.** The English claim says only that Hypothesis H implies infinitely many n with φ(n) = φ(n+2). That is exactly `Hypothesis → Result`. The listed examples check out: φ(4) = φ(6) = 2, φ(7) = φ(9) = 6, φ(8) = φ(10) = 4, φ(10) = φ(12) = 4, φ(26) = φ(28) = 12, and φ(32) = φ(34) = 16. The side remarks also seem fine: the unconditional result is open, and the powers-of-2 family needs Fermat primes.
- **From the wild part.** The open content of H is doing real work here. Infinitely many solutions to φ(n) = φ(n+k) is open for k = 2, so the Result does not follow from known mathematics. The proof uses H only for the pair X, 2X−1. That pair is the linear two-form case of Dickson's conjecture, which is still open, so the use is not decorative. It is still a weak use: a much smaller conjecture than H (Graham–Holt–Pomerance's P(a,b)) does the whole job. That makes it a reasonable corollary, not a deep one.
- **Novelty: known.** This is the standard conditional argument. If p and 2p−1 are both prime, then φ(2(2p−1)) = 2p−2 = φ(4p). It goes back to Graham, Holt and Pomerance, "On the solutions to φ(n) = φ(n+k)", and is restated by Ford et al. (arXiv 2002.12155): if n+1 and 2n+1 are prime and larger than k, then φ(k(2n+1)) = φ(2k(n+1)). The unconditional results (Ford et al., using Zhang–Maynard methods) cover only some even k ≤ 3570, and nothing I found confirms k = 2. So the conditional implication is known, and the unconditional statement is open.
- **Verdict.** Correct, but it is a textbook corollary of a long-known conditional result. It adds nothing new. Worth keeping only as a formalization exercise.

Search: "φ(n) = φ(n+2) infinitely many solutions p and 2p-1 prime Graham Holt Pomerance".

Sources:
- [Ford et al., Solutions of φ(n)=φ(n+k) and σ(n)=σ(n+k) (arXiv 2002.12155)](https://arxiv.org/pdf/2002.12155)
- [ar5iv version](https://ar5iv.labs.arxiv.org/html/2002.12155)
- [On the minimal number of solutions of φ(n+k)=Mφ(n) (arXiv 2110.05401)](https://arxiv.org/pdf/2110.05401)
- [Ford, phink.pdf](https://ford126.web.illinois.edu/wwwpapers/phink.pdf)
- [Graham–Holt–Pomerance context, Dartmouth](https://math.dartmouth.edu/~carlp/PDF/49.pdf)
- [Sillari, JIS vol. 26](https://cs.uwaterloo.ca/journals/JIS/VOL26/Sillari/sillari3.pdf)
