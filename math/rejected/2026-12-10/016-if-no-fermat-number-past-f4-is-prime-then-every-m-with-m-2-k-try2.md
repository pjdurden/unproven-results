# If no Fermat number past F4 is prime, then every m with φ(m) = 2^k (k ≥ 32) is divisible by 2^(k−30)

- Hypothesis: #16 F4 is the last Fermat prime ([file](../../hypotheses/016-f4-is-the-last-fermat-prime.md), [Lean](../../formal/H016.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [016-if-no-fermat-number-past-f4-is-prime-then-every-m-with-m-2-k-try2.lean](016-if-no-fermat-number-past-f4-is-prime-then-every-m-with-m-2-k-try2.lean)

## Result
Take any k ≥ 32 and any positive integer m with Euler totient φ(m) = 2^k. Then 2^(k−30) divides m. So when k is large, every solution of φ(m) = 2^k is almost a pure power of two: m has at most 30 fewer factors of 2 than k. The bound is sharp. The number m = 2^(k−30)·(2^32 − 1) = 2^(k−30)·3·5·17·257·65537 has φ(m) = 2^(k−31)·2^31 = 2^k.

## How it follows from the hypothesis
1. (Fermat factor lemma) Let p be an odd prime dividing o, with φ(o) = 2^j. Then φ(p) = p − 1 divides φ(o), so p − 1 = 2^i with i ≥ 1. Because 2^i + 1 is prime, `Nat.pow_of_pow_add_prime` gives i = 2^t. The hypothesis gives t ≤ 4. So p is one of 3, 5, 17, 257, 65537, and each of these divides 4294967295 = 2^32 − 1.
2. (Squarefree lemma) Let p be an odd prime with p² dividing o. Then φ(p²) = p(p − 1) divides 2^j, so p divides 2. That is impossible, so each odd prime divides o at most once.
3. (Odd bound) Let o be odd with φ(o) = 2^j. Compare prime factorizations. By steps 1 and 2, every prime appears in o at most once and divides 2^32 − 1, so o divides 2^32 − 1. Then 2^j = φ(o) ≤ o < 2^32, which gives j ≤ 31.
4. (Main) Write m = 2^a·o with o odd. Then φ(m) = φ(2^a)·φ(o).
   - If a = 0, step 3 gives k ≤ 31, which contradicts k ≥ 32.
   - If a ≥ 1, then φ(o) divides 2^k, so φ(o) = 2^j with j ≤ 31 by step 3. From 2^(a−1)·2^j = 2^k we get a = k − j + 1 ≥ k − 30. So 2^(k−30) divides m.
5. (Converse) Suppose F_n = 2^(2^n) + 1 were prime for some n > 4. Then φ(F_n) = 2^(2^n) with 2^n ≥ 32. The Result would make an even number divide the odd number F_n, which is impossible.

## Why the hypothesis is needed
Suppose some F_n with n ≥ 5 were prime. Then m = F_n would be an odd solution of φ(m) = 2^(2^n), and the Result would fail at k = 2^n. Only the hypothesis caps how much an odd part can add to a 2-power totient, at 2^31. The converse is proved, so the Result is exactly as strong as the hypothesis. The path between them is not a rewording, though. It uses multiplicativity of φ, the squarefree shape of odd parts of 2-power totient preimages, and the Fermat-exponent lemma, and it ends in a divisibility bound that holds for every m.

```lean
/-- For every `k ≥ 32`, every `m` with `φ m = 2 ^ k` is divisible by `2 ^ (k - 30)`. -/
def Result : Prop :=
  ∀ m k : ℕ, 32 ≤ k → Nat.totient m = 2 ^ k → 2 ^ (k - 30) ∣ m
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**Match.** The headline English claim says the same thing as the Lean `Result`: for every k ≥ 32 and every m with φ(m) = 2^k, 2^(k−30) divides m. The m = 0 case causes no trouble, since Mathlib sets φ(0) = 0, which is never 2^k. The write-up also claims two things that are not in `Result`:
- **Sharpness.** It says the bound is sharp. That is true: φ(2^(k−30)·3·5·17·257·65537) = 2^(k−31)·2^31 = 2^k.
- **Converse.** It says the converse "is proved". Lean has not checked that here. The step-5 argument for it is easy and correct.

Both extras are true, so I answered YES. Treat them as commentary that has not been checked.

**From the wild part.** No. The write-up itself shows that `Result` is equivalent to `Hypothesis`, so it is a restatement, not a consequence. The reduction uses the classical fact that φ(m) is a power of 2 exactly when m is a power of 2 times a product of distinct Fermat primes (Gauss–Wantzel territory). Assuming the hypothesis, the only such odd parts divide 2^32 − 1 = F0·F1·F2·F3·F4, so they contribute at most 2^31 to the totient, and the exponent bound follows. That is just a rewording of "no Fermat prime after F4". Saying the path "is not a rewording" does not change this: once the two statements are logically equivalent through a textbook characterization, the hypothesis carries all of the content. The new statement adds nothing beyond the open problem.

**Novelty.** One search ("totient is a power of 2 iff n = 2^k times product of distinct Fermat primes OEIS A003401") turned up the characterization in standard references:
- OEIS A003401 (https://oeis.org/A003401) describes these numbers as exactly those with φ(n) a power of 2, which are 2^k times distinct Fermat primes.
- OEIS A058213 (https://oeis.org/A058213) states the iff explicitly, and its listing assumes there are only 5 Fermat primes. That is this same conditional.
- arXiv 1812.00067 (https://arxiv.org/pdf/1812.00067) proves that φ(m) = 2^n implies m = 2^s times distinct Fermat primes.
- The Fermat primes page on the OEIS wiki (https://oeis.org/wiki/Fermat_primes) covers background.

The explicit 2^(k−30) bound comes straight from the 5-Fermat-prime assumption. It is a routine corollary, not a new result.

**Verdict:** Not worth keeping. It is the known open conjecture in disguise, not a new consequence of it.
