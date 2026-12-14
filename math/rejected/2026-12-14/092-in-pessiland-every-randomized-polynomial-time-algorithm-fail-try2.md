# In Pessiland, every randomized polynomial-time algorithm fails on some sampled instance of a fixed NP problem

- Hypothesis: #92 We live in Pessiland ([file](../../hypotheses/092-we-live-in-pessiland.md), [Lean](../../formal/H092.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [092-in-pessiland-every-randomized-polynomial-time-algorithm-fail-try2.lean](092-in-pessiland-every-randomized-polynomial-time-algorithm-fail-try2.lean)

## Result
There is an NP language L and a polynomial-time sampler S, with seed length given by a polynomial m, such that no randomized polynomial-time algorithm is reliable on every instance S can produce. Let A be any polynomial-time algorithm. It reads an instance x, the strings 1^n and 1^k, and a random string of length q(n+k), and outputs bits. Then there are n, k ≥ 1 and a seed s of length m(n) such that, on the sampled instance x = S(1^n; s), A outputs the correct one-bit answer to "x ∈ L" with probability at most 3/4.

So in Pessiland, no randomized polynomial-time algorithm answers correctly with probability above 3/4 on every instance this sampler can produce. In particular, this NP problem cannot be solved by randomized polynomial-time algorithms with two-sided error, even when only the instances in this sampler's support count. This is a different conclusion from P ≠ NP. Here the algorithm may be randomized and may err on either side, and it only has to work on the image of one sampler.

## How it follows from the hypothesis
1. Unpack Hypothesis to get L, S and m with L in NP, S polynomial-time, and (L, S, m) not in AvgBPP.
2. Fix a polynomial-time A and a polynomial q, and suppose the conclusion fails. Then for every n, every k ≥ 1 and every seed s of length m(n), A outputs `answer L x` with probability greater than 3/4.
3. Counting lemma (`prob_add_compl`): for any predicate P on strings of length N, prob(P) + prob(¬P) = 1. This follows from the bijection between {P} ⊕ {¬P} and all functions Fin N → Bool, together with the count of 2^N strings in total (`card_total`).
4. Monotonicity lemma (`prob_mono`): if P implies Q pointwise, then prob(P) ≤ prob(Q). This uses an injection from the first subtype into the second.
5. Lemma `key`: the correct answer `[b]` is never the empty string. So "wrong and nonempty" implies "not correct", and so does "don't know". If the probability of a correct output is above 3/4, steps 3 and 4 show that each of these two events has probability at most 1/4, and "don't know" has probability strictly below 1/4.
6. Step 5 gives the first AvgBPP condition: on every sampled x, a wrong answer has probability at most 1/4.
7. For the second AvgBPP condition, step 5 shows that no seed of length m(n) makes "don't know" occur with probability at least 1/4. A predicate that fails on every string of the right length has probability 0 (`prob_eq_zero_of`), and 0 ≤ 1/k.
8. Steps 6 and 7 show that (L, S, m) is in AvgBPP, which contradicts step 1.

## Why the hypothesis is needed
The Result says that some samplable NP problem cannot be solved in randomized polynomial time with confidence 3/4 on its whole sample space. That implies P ≠ NP, so it cannot be proved without some assumption. The average-case hardness half of the hypothesis supplies it. The averaging and complement argument above then turns errorless average-case hardness into the failure of two-sided-error algorithms on single instances.

The proof does not use the half that says one-way functions do not exist. In the frozen definitions, that half only concerns functions applied to one-element tuples, while the hard distribution is sampled from two-element tuples. Connecting the two would require building Turing machines in Lean.

```lean
/-- Some NP language has a polynomial-time sampler such that every randomized polynomial-time
algorithm, on some sampled instance, outputs the correct membership bit with probability at
most `3/4`. -/
def Result : Prop :=
  ∃ (L : Set (List Bool)) (S : List (List Bool) → List Bool) (m : Polynomial ℕ),
    InNP L ∧ PolyTime S ∧
    ∀ (A : List (List Bool) → List Bool) (q : Polynomial ℕ), PolyTime A →
      ∃ n k : ℕ, 1 ≤ k ∧ ∃ s : List Bool, s.length = m.eval n ∧
        prob (q.eval (n + k)) (fun r =>
          A [S [unary n, s], unary n, unary k, r] = answer L (S [unary n, s])) ≤ 3 / 4
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English text claims slightly more than the Lean Result does. It says "there are n, k ≥ 1". In the Lean `Result`, only `1 ≤ k` is required, so n = 0 is allowed. The English adds a condition on n that Lean never proves. The rest of the English, including the AvgBPP framing and the remarks on two-sided error and the sampler's support, matches the Lean. Since the brief says to answer NO when unsure, this mismatch counts against it.
- **FROM_WILD:** The proof uses only the first half of the hypothesis, `NPHardOnAverage`. The authors say themselves that the "no one-way functions" half is never used. The wild part of Pessiland is that combination: average-case hardness *together with* no one-way functions. Average-case hardness on its own is the standard assumption that also holds in Minicrypt and Cryptomania. So the hypothesis is used only through a much weaker conjunct, and nothing in the Result depends on what makes Pessiland distinctive. The step from "distributional NP is not in AvgBPP" to "some NP language has no BPP-style algorithm that is right with probability above 3/4 on every sampled instance" is the routine direction: worst-case solvability trivially gives errorless average-case solvability. The proof is a direct unpacking of the definitions plus a complement-probability argument. The title "In Pessiland, …" suggests a connection to the wild hypothesis that the Result does not have.
- **NOVELTY:** This is standard folklore. It is the trivial direction of the average-case versus worst-case relationship (DistNP ⊄ AvgBPP implies NP ⊄ BPP), which Impagliazzo's five-worlds paper and the Bogdanov–Trevisan survey both take for granted. One search found the survey but did not turn up the exact statement written out. I'm calling it KNOWN because the result follows straight from the definitions.
- **Verdict:** Not worth keeping. It is a decorative use of a weak conjunct, the result is trivially known, and the English slightly overclaims.

Sources:
- [Bogdanov & Trevisan, Average-Case Complexity (arXiv cs/0606037)](https://arxiv.org/abs/cs/0606037)
- [ECCC TR06-073](https://eccc.weizmann.ac.il/report/2006/073)
- [Impagliazzo's five worlds (Computational Complexity blog)](https://blog.computationalcomplexity.org/2004/06/impagliazzos-five-worlds.html)
