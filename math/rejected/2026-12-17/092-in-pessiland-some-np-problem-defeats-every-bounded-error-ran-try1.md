# In Pessiland, some NP problem defeats every bounded-error randomized algorithm on the instances of a samplable distribution

- Hypothesis: #92 We live in Pessiland ([file](../../hypotheses/092-we-live-in-pessiland.md), [Lean](../../formal/H092.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [092-in-pessiland-some-np-problem-defeats-every-bounded-error-ran-try1.lean](092-in-pessiland-some-np-problem-defeats-every-bounded-error-ran-try1.lean)

## Result
There is a language L in NP and a polynomial-time sampler S with seed length m with the following property. Take any polynomial-time randomized algorithm A with coin length q. A gets a sampled instance x = S(1^n; s), the strings 1^n and 1^k, and random coins. A cannot have error probability strictly below 1/4 on every instance in the support of the distribution, for every n and every k ≥ 1. A "don't know" output counts as an error.

So NP is not in randomized polynomial time, even when the inputs are limited to the instances that one efficient sampler can produce. This is worst-case hardness, but only over the support of the sampler. It is stronger than P ≠ NP, which needs no randomness and no samplability. It is also a different kind of statement from average-case hardness.

## How it follows from the hypothesis
1. Unpack Pessiland. This gives L, S and m where L is in NP, S runs in polynomial time, and (L, S, m) is not in AvgBPP.
2. Suppose a polynomial-time A with coin length q has error below 1/4 on every sampled instance (the property `DecidesOnSupport`). We show that the same A, with the same q, is an errorless heuristic scheme. That contradicts step 1.
3. `prob` is monotone (lemma `prob_mono`): if P implies Q pointwise, then prob P ≤ prob Q. The proof injects the set of coin strings that satisfy P into the set that satisfies Q.
4. Wrong-answer bound: the event "wrong and not don't-know" is contained in the event "wrong". So its probability is below 1/4, which gives the first clause of AvgBPP.
5. Don't-know bound: the correct answer is always a one-bit list, so the output `[]` is always wrong. Then Pr["don't know"] ≤ Pr[wrong] < 1/4 for every seed of the right length. So no seed has don't-know probability of at least 1/4. By `prob_eq_zero`, the fraction of such seeds is 0, which is at most 1/k. This is the second clause of AvgBPP.
6. Steps 4 and 5 put (L, S, m) in AvgBPP, which is a contradiction.

## Why the hypothesis is needed
The Result implies that NP is not contained in BPP restricted to samplable supports. In particular it implies P ≠ NP, so it cannot be proved outright. The NP-hard-on-average half of Pessiland supplies the hard pair (L, S). The argument turns that average-case hardness against errorless schemes into worst-case-on-support hardness against algorithms that are also allowed to err. The key step is that a bounded-error algorithm cannot say "don't know" too often.

```lean
/-- `A` (with coin length `q`) decides `L` with error probability strictly below `1/4`
on every instance in the support of the sampled distribution `S (1^n; s)`, for all `n`
and every value of the auxiliary parameter `k ≥ 1`. A "don't know" output counts as
an error. -/
def DecidesOnSupport (L : Set (List Bool)) (S : List (List Bool) → List Bool)
    (m : Polynomial ℕ) (A : List (List Bool) → List Bool) (q : Polynomial ℕ) : Prop :=
  ∀ n k : ℕ, 1 ≤ k → ∀ s : List Bool, s.length = m.eval n →
    prob (q.eval (n + k)) (fun r =>
      A [S [unary n, s], unary n, unary k, r] ≠ answer L (S [unary n, s])) < 1 / 4

/-- Some NP language with a polynomial-time sampler cannot be decided with bounded error
by any polynomial-time randomized algorithm, even restricted to sampled instances. -/
def Result : Prop :=
  ∃ (L : Set (List Bool)) (S : List (List Bool) → List Bool) (m : Polynomial ℕ),
    InNP L ∧ PolyTime S ∧
      ∀ (A : List (List Bool) → List Bool) (q : Polynomial ℕ), PolyTime A →
        ¬ DecidesOnSupport L S m A q
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English restates the Lean `Result` correctly. But it presents the Result as something new: "worst-case hardness, but only over the support of the sampler", "even when the inputs are limited to…", "a different kind of statement from average-case hardness". In fact the Result is equivalent to plain NP ⊄ BPP, roughly speaking, up to the error threshold and the dummy `1^k` input. Take S(1^n; s) = s with m(n) = n. The support is then every string of length n, so `DecidesOnSupport` for every n just means A decides L everywhere with error below 1/4. In the other direction, a BPP algorithm amplified below 1/4 decides L on every support. The "restricted to samplable supports" framing adds nothing, so the English claims more novelty than the Result has. I was unsure here, and the rule says to answer NO when unsure.
- **FROM_WILD.** The Result uses only the first conjunct, `NPHardOnAverage`. The wild part of Pessiland is the second conjunct, ¬∃ one-way function, and the proof never uses it. That conjunct only makes the hypothesis stronger, so it is decorative. What the proof actually shows is the standard one-line fact that being easy in the worst case makes a problem easy on average: a bounded-error decider for NP, here on the sampler's support, gives an errorless heuristic scheme for (L, S). Equivalently, being hard on average implies being hard in the worst case. This is the trivial direction in Levin's and Impagliazzo's framework: it is why Heuristica and Pessiland both sit inside "NP ⊄ BPP". The conclusion, NP ⊄ BPP, is a standard conjecture that is much weaker than Pessiland. Nothing about the absence of one-way functions, which is what makes Pessiland unusual, plays any part.
- **NOVELTY.** This is textbook material. In Impagliazzo's five worlds, Algorithmica (NP ⊆ BPP, or something morally equivalent) implies every NP problem is easy on average. Pessiland excludes Algorithmica by definition, so in Pessiland NP ⊄ BPP. The only content is the observation that a "don't know" answer counts as an error, and that is routine. Search: "Impagliazzo five worlds Pessiland average-case hardness implies NP not in BPP worst-case". The results confirm the hierarchy of worlds. None of them treats this implication as a separate result, which is consistent with it being folklore.
- **Verdict:** not worth keeping. The Result is a restatement of NP ⊄ BPP, obtained from the half of the hypothesis that isn't wild, by the trivial direction of the worst-case/average-case relationship.

Sources:
- [Impagliazzo, A Personal View of Average-Case Complexity (Columbia copy)](https://www.cs.columbia.edu/~tal/3261/Impagliazzo5worlds.pdf)
- [Impagliazzo 1995 (StFX copy)](https://people.stfx.ca/tjsmith/lec/W23CSCI435/Imp95.pdf)
- [Russell, five worlds notes](https://www.cs.mun.ca/~kol/courses/6743-w15/papers/russell-fiveworlds.pdf)
- [UvA complexity lecture 12 (2026)](https://staff.science.uva.nl/r.dehaan/complexity2026/files/lecture12.pdf)
- [Kabanets, SFU lecture notes](https://www2.cs.sfu.ca/~kabanets/881/scribe_notes/lec8.pdf)
- [J. Cryptology 2024, fine-grained crypto / Pessiland](https://link.springer.com/article/10.1007/s00145-024-09518-1)
- [Fortnow blog post (cited source)](https://blog.computationalcomplexity.org/2004/06/impagliazzos-five-worlds.html)
