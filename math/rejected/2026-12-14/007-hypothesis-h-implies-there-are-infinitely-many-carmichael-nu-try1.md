# Hypothesis H implies there are infinitely many Carmichael numbers with exactly three prime factors

- Hypothesis: #7 Schinzel's hypothesis H ([file](../../hypotheses/007-schinzel-s-hypothesis-h.md), [Lean](../../formal/H007.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [007-hypothesis-h-implies-there-are-infinitely-many-carmichael-nu-try1.lean](007-hypothesis-h-implies-there-are-infinitely-many-carmichael-nu-try1.lean)

## Result

There are infinitely many Carmichael numbers that are the product of exactly three distinct primes. A Carmichael number is a composite `m > 1` such that `b^(m-1) ≡ 1 (mod m)` for every `b` coprime to `m`. Alford, Granville and Pomerance proved that there are infinitely many Carmichael numbers. It is still open whether infinitely many of them have exactly three prime factors.

## How it follows from the hypothesis

1. For `c > 0` let `L_c = cX + 1`. It has degree 1 and value 1 at 0. Suppose `L_c = a·b`. The degrees add up to 1, so one factor is a constant `C a₀`. Evaluating at 0 gives `a₀ · b(0) = 1`, so `a₀` is a unit. Hence `L_c` is irreducible in `ℤ[X]`, and its leading coefficient `c` is positive.
2. Take `S = {6X+1, 12X+1, 18X+1}`. At `n = 0` every factor equals 1, so the product equals 1 there. No prime divides 1, so the product has no fixed prime divisor.
3. Hypothesis H gives infinitely many `k` with `6k+1`, `12k+1` and `18k+1` all prime. Each such `k` is positive, because `6·0+1 = 1` is not prime.
4. Korselt-type step. Let `m = pqr` with distinct primes `p, q, r`, and suppose each of `p-1`, `q-1`, `r-1` divides `m-1`. Take `b` coprime to `m` and any `s ∈ {p, q, r}`. Fermat gives `b^(s-1) ≡ 1 (mod s)`. Raising this to the power `(m-1)/(s-1)` gives `b^(m-1) ≡ 1 (mod s)`. The Chinese remainder theorem combines the three congruences into one modulo `pqr`.
5. Chernick's identity: `(6k+1)(12k+1)(18k+1) - 1 = 36k(36k²+11k+1)`. The right side is divisible by `6k`, `12k` and `18k`. The product is composite and greater than 1, so by step 4 it is a Carmichael number with exactly three prime factors.
6. The map `k ↦ (6k+1)(12k+1)(18k+1)` is strictly increasing, so it is injective. The image of the infinite set from step 3 is therefore infinite, and it lies inside the set in Result.

## Why the hypothesis is needed

Without some such assumption, nobody knows whether infinitely many Carmichael numbers have exactly three prime factors. The Alford–Granville–Pomerance construction gives no control over how many prime factors each number has. Result needs the three linear forms `6k+1`, `12k+1`, `18k+1` to be prime together infinitely often. Hypothesis H supplies exactly that kind of simultaneous prime values.

```lean
/-- `m` is a Carmichael number: composite, greater than one, and every base coprime to `m`
satisfies Fermat's congruence modulo `m`. -/
def IsCarmichael (m : ℕ) : Prop :=
  ¬ m.Prime ∧ 1 < m ∧ ∀ b : ℕ, Nat.Coprime b m → b ^ (m - 1) ≡ 1 [MOD m]

/-- There are infinitely many Carmichael numbers that are products of exactly three distinct
primes. -/
def Result : Prop :=
  Set.Infinite {m : ℕ | IsCarmichael m ∧
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p < q ∧ q < r ∧ m = p * q * r}
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English claim ("infinitely many Carmichael numbers with exactly three prime factors") matches `Result`. `Result` asks for three distinct primes p < q < r, but that is no stronger, because Carmichael numbers are squarefree anyway. The `IsCarmichael` definition is the standard one: composite, greater than 1, and Fermat's congruence holds for every base coprime to m.
- **FROM_WILD:** The conclusion is genuinely open without an assumption. Alford, Granville and Pomerance give no control over how many prime factors their Carmichael numbers have. The proof needs 6k+1, 12k+1 and 18k+1 to be prime together infinitely often, which is real prime-pattern content and not a disguised restatement. The extra steps (the Korselt-type argument and Chernick's identity) are genuine work. Caveat: the proof uses Hypothesis H only on one fixed set of three linear polynomials. That is the much weaker Dickson / prime k-tuples special case, so the full strength of H is far more than needed. I count this as a legitimate use of the open part of the hypothesis, not a decorative one, but it is borderline under the "instantiated" criterion.
- **NOVELTY:** This is a textbook result. Chernick (1939) showed that (6k+1)(12k+1)(18k+1) is a Carmichael number whenever all three factors are prime. It is standard that Dickson's conjecture, and therefore Hypothesis H, implies infinitely many such numbers. The OEIS entry says this explicitly, and recent papers still call the unconditional statement open. Verdict: a correct formalisation of a known conditional result, with no new mathematics. It is worth keeping only as a formalisation exercise.
- **Search:** "Chernick (6k+1)(12k+1)(18k+1) Carmichael infinitely many three prime factors conditional Dickson conjecture".

Sources:
- [OEIS A033502](https://oeis.org/A033502)
- [On Generalized Carmichael Numbers (arXiv 2103.04883)](https://arxiv.org/pdf/2103.04883)
- [Wright, Carmichael Numbers with Prime Numbers of Prime Factors (arXiv 2206.07254)](https://arxiv.org/pdf/2206.07254)
- [Dubner, JIS Vol. 5 (2002)](https://cs.uwaterloo.ca/journals/JIS/VOL5/Dubner/dubner6.html)
- [A Note on Carmichael Numbers of the form (d+1)(3d+1)(4d+1) (arXiv 2610.24042)](https://arxiv.org/pdf/2610.24042)
