# In Pessiland, every polynomial-time function can be inverted on a noticeable fraction of inputs using one fixed advice string, for infinitely many lengths

- Hypothesis: #92 We live in Pessiland ([file](../../hypotheses/092-we-live-in-pessiland.md), [Lean](../../formal/H092.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [092-in-pessiland-every-polynomial-time-function-can-be-inverted-try2.lean](092-in-pessiland-every-polynomial-time-function-can-be-inverted-try2.lean)

## Result
Take any function F computable in polynomial time. In Pessiland there is a polynomial-time algorithm A, a polynomial q and an exponent c with the following property. For infinitely many input lengths n, one fixed string r of length q(n) can be hard-wired as A's coins. The resulting algorithm, which uses no further randomness, then inverts F on at least a 1/n^c fraction of all inputs of length n. Here "inverts" means it outputs some w with F[w] = F[x].

So the randomized inverters that exist because there are no one-way functions can be replaced by deterministic inverters with polynomial advice. These inverters work on a fixed, noticeable fraction of inputs, for every polynomial-time function. This rules out one-way functions that are secure even against algorithms given polynomial-length advice. Most cryptographic candidates are believed to be exactly that kind of function.

## How it follows from the hypothesis
1. Fix a polynomial-time F and let f(x) = F[x]. F computes f, so the first clause of `IsOneWay f` holds. Pessiland says f is not one-way, so the second clause must fail.
2. Negating that clause gives a polynomial-time inverter A, a polynomial q and an exponent c. For every N there is some n ≥ N with n ≥ 1 at which A succeeds with probability at least 1/n^c. The probability is taken over a random string z of length n + q(n): the first n bits are the input x and the rest are A's coins.
3. Splitting lemma. A bit vector of length m + q corresponds exactly to a pair (x, y) of vectors of lengths m and q, via `Fin.append`. The list of the joined vector is `ofFn x ++ ofFn y`, so `take m` recovers x and `drop m` recovers y.
4. Counting. Through that correspondence, the successful pairs (x, r) form a sigma type over the coin strings r. So the number of successes equals the sum over all 2^q coin strings of the number of inputs x that succeed with those coins.
5. Averaging. Suppose every coin string r gave a success fraction below a = 1/n^c. Then each of the 2^q counts would be below a·2^m. The total would be below a·2^m·2^q = a·2^(m+q), so the joint success probability would be below a. That contradicts step 2. So some r of length q(n) does reach fraction a.
6. Steps 2 and 5 together give the inverter A, the polynomial q, the exponent c, and for every N a length n ≥ N with a good advice string r. That is the Result.

## Why the hypothesis is needed
The Result applies to every polynomial-time function. Its strength comes entirely from the claim that one-way functions do not exist. Without that claim, any function believed one-way against advice-taking adversaries would be a counterexample: such a function cannot be inverted on a 1/n^c fraction even with the best fixed advice. Proving the Result outright would therefore show that no such function exists, which is far beyond current knowledge. The NP-hard-on-average half of Pessiland plays no part in the proof.

```lean
/-- Every polynomial-time function `x ↦ F [x]` has a polynomial-time inverter `A` with a
coin length `q` and an exponent `c` such that, for infinitely many lengths `n`, a single
fixed coin string `r` makes `A` invert `F` on at least a `1/n^c` fraction of all inputs of
length `n`. -/
def Result : Prop :=
  ∀ F : List (List Bool) → List Bool, PolyTime F →
    ∃ (A : List (List Bool) → List Bool) (q : Polynomial ℕ) (c : ℕ), PolyTime A ∧
      ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧ ∃ r : List Bool, r.length = q.eval n ∧
        1 / (n : ℝ) ^ c ≤ prob n (fun x => F [A [unary n, F [x], r]] = F [x])
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: The English claim matches the Lean Result. Both say: for every poly-time F there is an A, a q and a c such that, for infinitely many n, one fixed coin string r of length q(n) makes A invert F on at least a 1/n^c fraction of inputs of length n. The extra prose about ruling out OWFs secure against advice-taking adversaries is just the contrapositive. It does not claim more than the Result.

FROM_WILD is NO. The Result is the negation of the `IsOneWay` definition plus a routine averaging step.
- Negating "every inverter succeeds with probability < 1/n^c for all large n" gives, by plain logic, a poly-time inverter that succeeds with probability ≥ 1/n^c for infinitely many n.
- Fixing the coins of a randomized algorithm to the best string is the standard averaging argument. It is a textbook move, as in Adleman's BPP ⊆ P/poly argument and Goldreich's *Foundations of Cryptography* Vol. 1.
- The NP-hard-on-average half of Pessiland is never used, as the write-up admits. So the "wild" part is the combination, and it plays no role. Only "no OWF" is used, and only by applying its definition to F, which is a restatement.
- The Result is therefore just a slightly reformatted form of the assumption that no OWF exists, closer to a lemma than a consequence. It is also weaker than what is known: Impagliazzo–Luby (1989) shows that without OWFs you can even invert *distributionally* (output a near-uniform preimage), and with uniform inverters rather than advice.

NOVELTY is KNOWN. The search found coin-fixing and averaging arguments for infinitely-often OWFs in the standard literature. Not worth keeping.

Sources:
- [arXiv 2409.12744 (Lemma 5.4, averaging argument for infinitely-often inversion)](https://arxiv.org/pdf/2409.12744)
- [arXiv 1906.10837 (infinitely-often and non-uniform OWF definitions)](https://arxiv.org/pdf/1906.10837)
- [Hirsch–Itsykson, ECCC TR07-117](https://eccc.weizmann.ac.il/report/2007/117)
- [AMS St. Petersburg Math J. 2010](https://www.ams.org/spmj/2010-21-03/S1061-0022-10-01103-9/)
- [NSF PAR 10418688 (MKtP and infinitely-often OWFs)](https://par.nsf.gov/servlets/purl/10418688)
- [Fortnow, Impagliazzo's Five Worlds](https://blog.computationalcomplexity.org/2004/06/impagliazzos-five-worlds.html)
