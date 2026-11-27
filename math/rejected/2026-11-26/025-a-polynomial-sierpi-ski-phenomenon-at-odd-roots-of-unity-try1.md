# A polynomial Sierpiński phenomenon at odd roots of unity

- Hypothesis: #25 An odd covering system exists ([file](../../hypotheses/025-an-odd-covering-system-exists.md), [Lean](../../formal/H025.lean))
- Date: 2026-11-26
- Status: REJECTED
- Lean: [025-a-polynomial-sierpi-ski-phenomenon-at-odd-roots-of-unity-try1.lean](025-a-polynomial-sierpi-ski-phenomenon-at-odd-roots-of-unity-try1.lean)

## Result
There is a complex polynomial K such that for every m ≥ 0, the polynomial K(X)·X^m + 1 vanishes at the primitive root of unity exp(2πi/n) for some odd n > 1.

Put another way, every polynomial in the family K·X^m + 1 has a factor Φ_n(X) over ℂ, where Φ_n is a cyclotomic polynomial of odd order n > 1. This is the polynomial version of a Sierpiński number. The covering system plays the role that the classical covering {0 mod 2, 0 mod 3, 1 mod 4, 3 mod 8, 7 mod 12, 23 mod 24} plays for 78557. Distinct moduli n give distinct primitive roots of unity. So the coprimality that the integer construction gets from carefully chosen primes comes for free here.

## How it follows from the hypothesis
1. Take an odd covering: a finite set S of distinct odd moduli n > 1, with residues a(n), such that every integer x satisfies x ≡ a(n) (mod n) for some n ∈ S.
2. For n ∈ S, let z_n = exp(2πi/n). Each z_n is a primitive n-th root of unity, so z_n^n = 1 and z_n ≠ 0.
3. The map n ↦ z_n is injective on S, because a primitive root of unity has only one order. So the points z_n, n ∈ S, are pairwise distinct.
4. Lagrange interpolation over these finitely many distinct nodes gives a polynomial K with K(z_n) = -z_n^(-a(n)) for every n ∈ S.
5. Fix m ≥ 0. The covering gives some n ∈ S with m ≡ a(n) (mod n), so m - a(n) = n·k. Then z_n^(-a(n))·z_n^m = (z_n^n)^k = 1.
6. Therefore (K·X^m + 1)(z_n) = -z_n^(-a(n))·z_n^m + 1 = -1 + 1 = 0, and n is odd and greater than 1.

## Why the hypothesis is needed
The Result essentially implies the Hypothesis, so it cannot be proved without an odd covering. Here is the argument (it is not formalized below):
- Suppose K works. For each odd n > 1 that is used, the condition K(z_n)·z_n^m = -1 fixes z_n^m, and so fixes m mod n. Each n therefore accounts for one residue class of m.
- If only finitely many n are used, these classes cover ℕ with distinct odd moduli greater than 1. By periodicity modulo their lcm they also cover ℤ, which is an odd covering.
- If infinitely many n are used, then |K| = 1 at infinitely many points of the unit circle. That forces K = c·X^j with |c| = 1. Looking at the exponents m + j that are powers of 2 then shows that no such monomial works.

So a proof of the Result has to produce a finite odd covering, which is exactly what the wild claim provides.

```lean
/-- The primitive `n`-th root of unity `exp(2πi/n)`. -/
def primRoot (n : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)

/-- Polynomial Sierpinski property: a single complex polynomial `K` such that every
member of the family `K * X^m + 1` vanishes at a primitive root of unity of odd order
greater than 1. -/
def Result : Prop :=
  ∃ K : Polynomial ℂ, ∀ m : ℕ, ∃ n : ℕ, Odd n ∧ 1 < n ∧
    (K * Polynomial.X ^ m + 1).eval (primRoot n) = 0
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH: NO.** The main English sentence matches the Lean `Result`: one K ∈ ℂ[X] such that for every m, K·X^m+1 vanishes at exp(2πi/n) for some odd n>1. But the line "Put another way, every polynomial in the family has a factor Φ_n(X) over ℂ" is false. K has complex coefficients, so a zero at one primitive n-th root gives only the factor (X − z_n), not the whole Φ_n. The Lagrange-interpolated K controls only z_n itself, not its Galois conjugates. The English therefore claims more than `Result` says. The "Why the hypothesis is needed" section is unformalized, and Lean does not back it.
- **FROM_WILD: NO.** By the paper's own converse argument, `Result` is equivalent to the hypothesis. I checked that argument. If infinitely many n occur, the Laurent polynomial K(z)·K̄(1/z) − 1 has infinitely many zeros on the unit circle, so it is identically zero. That forces K = c·X^j, and the powers-of-2 exponents rule out a monomial. If only finitely many n occur, you get an odd covering of ℕ, which extends to ℤ by periodicity. The forward direction just encodes the covering at roots of unity with interpolation, which is the standard trick. So the hypothesis is not driving a new consequence. `Result` is the same open problem in different notation. It is also a dead end: most people believe odd coverings do not exist (Erdős–Selfridge, and Balister et al. show the moduli would have to be non-squarefree), so `Result` is most likely false.
- **NOVELTY: KNOWN.** This is Schinzel's classical link (1967, "Reducibility of polynomials and covering systems of congruences") between odd covering systems and reducibility of f(x)·x^n + 1 through cyclotomic factors. Filaseta's notes state the mechanism: if Φ_m divides f·x^a + 1, then Φ_m divides f·x^n + 1 exactly when n ≡ a (mod m), and Schinzel's reducibility-for-all-n question reduces to the existence of an odd covering. The ℂ-coefficient, single-root version here is a weaker restatement of that known equivalence.
- **Verdict:** not worth keeping.

Searches: "Schinzel covering odd moduli x^n f(x) + 1 reducible cyclotomic factor".

Sources:
- [Filaseta, Illinois talk](https://people.math.sc.edu/filaseta/seminars/illinoistalk0399.pdf)
- [Filaseta notes, Part III](https://people.math.sc.edu/filaseta/seminars/notes021299.pdf)
- [Filaseta MSRI lecture](https://people.math.sc.edu/filaseta/seminars/MSRI2002/MSRILecture102002.pdf)
- [Filaseta–Ford–Konyagin, "On an irreducibility theorem of A. Schinzel"](https://ford126.web.illinois.edu/wwwpapers/ffk.pdf)
- [Illinois J. Math paper](https://projecteuclid.org/download/pdf_1/euclid.ijm/1256060421)
- [Erdős problem #7](https://www.erdosproblems.com/7)
