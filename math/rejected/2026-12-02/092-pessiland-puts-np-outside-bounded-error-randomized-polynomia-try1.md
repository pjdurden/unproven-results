# Pessiland puts NP outside bounded-error randomized polynomial time at some input scale

- Hypothesis: #92 We live in Pessiland ([file](../../hypotheses/092-we-live-in-pessiland.md), [Lean](../../formal/H092.lean))
- Date: 2026-12-02
- Status: REJECTED
- Lean: [092-pessiland-puts-np-outside-bounded-error-randomized-polynomia-try1.lean](092-pessiland-puts-np-outside-bounded-error-randomized-polynomia-try1.lean)

## Result
Some language L in NP, together with a length scale g : ℕ → ℕ, defeats every randomized polynomial-time algorithm B in the worst case. Take any polynomial q. Then there are parameters n and k ≥ 1 and an instance x of length at most g(n) with the following property: when B runs on x with 1^n, 1^k and q(n+k) random coins, it gives a wrong answer or no answer with probability at least 1/4.

This is worst-case hardness against algorithms that use randomness and are allowed to abstain. It is a randomized and abstaining form of "NP is not easy", not the deterministic P ≠ NP listed with the hypothesis. The scale g is the largest output length of the hard sampler at seed length m(n).

## How it follows from the hypothesis
1. Monotonicity (`prob_mono`): if P implies Q on all strings of length M, then prob M P ≤ prob M Q. This holds because the subtype of seeds satisfying P injects into the subtype satisfying Q.
2. Empty event (`prob_false_le`): the event `False` has probability 0, so it is at most 1/k.
3. Seed representation (`exists_ofFn`): every list of length M has the form `List.ofFn r` for some r : Fin M → Bool.
4. From the hypothesis, take L in NP, a sampler S and a seed polynomial m with ¬InAvgBPP L S m. Set g(n) to the maximum of |S(1^n; r)| over all seeds r of length m(n), a finite supremum. By step 3, every sample has length at most g(n).
5. Suppose some polynomial-time B and polynomial q beat the result. Then B errs or abstains with probability below 1/4 on every x of length at most g(n). By step 4 this covers every sample S(1^n; s).
6. Use B directly as an errorless heuristic scheme. Its probability of a wrong committed answer is at most its probability of any wrong output (step 1), so it is below 1/4. Abstaining, meaning output `[]`, is a wrong output because `answer` is always a one-bit list. So the abstain probability is also below 1/4 on every sample (step 1). The set of seeds where B abstains with probability at least 1/4 is therefore empty, and its probability is 0, which is at most 1/k (steps 1 and 2).
7. So (L, S) is in AvgBPP, which contradicts step 4.

## Why the hypothesis is needed
To prove Result without the hypothesis, you would have to show that some NP language can't be decided by any polynomial-time multi-stack Turing machine, even a deterministic one that ignores its coins. That is a P ≠ NP-type separation, and it is open. The hypothesis supplies exactly the missing hardness: average-case hardness on a samplable distribution, which turns into worst-case hardness on that sampler's range.

```lean
/-- No polynomial-time randomized algorithm `B` (given `x`, `1^n`, `1^k` and `q(n+k)`
random coins) answers `x ∈ L` correctly with probability above `3/4` on every instance of
length at most `g n`. -/
def WorstCaseHard (L : Set (List Bool)) (g : ℕ → ℕ) : Prop :=
  ∀ (B : List (List Bool) → List Bool) (q : Polynomial ℕ), PolyTime B →
    ∃ n k : ℕ, 1 ≤ k ∧ ∃ x : List Bool, x.length ≤ g n ∧
      (1 / 4 : ℝ) ≤ prob (q.eval (n + k)) (fun r => B [x, unary n, unary k, r] ≠ answer L x)

def Result : Prop :=
  ∃ L : Set (List Bool), InNP L ∧ ∃ g : ℕ → ℕ, WorstCaseHard L g
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** Result says there is an L in NP and a length function g such that every polynomial-time B and every q fail with probability at least 1/4 on some x with |x| ≤ g(n). The English says the same thing. The remark that g is the sampler's maximum output length only explains the witness the proof uses. It doesn't add anything to the statement. Note that g is existential and B has no length restriction, so Result is really just "L is not decidable in bounded-error randomized polynomial time (with abstention)". It is a form of NP ⊄ BPP, and the "at some input scale" wording adds nothing real.
- **FROM_WILD: NO.**
  - Only the conjunct `NPHardOnAverage` is used. The conjunct `¬∃ OWF`, which is what makes this Pessiland and the "wild" part, is never used. Any world with average-case hard NP gives the same result: Pessiland, Minicrypt or Cryptomania.
  - The implication itself is a textbook fact. If (L, D) is average-case hard for a samplable D, then L is not in BPP, because a worst-case BPP algorithm for L is automatically an errorless heuristic scheme on any distribution. The proof unpacks exactly this: B is used directly as the heuristic scheme, and the abstain set is empty.
  - So the result is a weakening of one conjunct, and that conjunct is the standard non-wild one. The hypothesis is used only in a trivial, decorative way.
- **NOVELTY: KNOWN.** Impagliazzo's paper places Pessiland and Heuristica in a world where P ≠ NP. Lecture notes describe Pessiland as distNP ⊄ avg-P, hence P ≠ NP. "Average-case hard implies worst-case hard (not in BPP)" is folklore. Searched for "Impagliazzo five worlds Pessiland average-case hardness NP implies NP not in BPP".
- **Verdict:** not worth keeping. It is a restatement of a known, trivial consequence of the non-wild half of the hypothesis.
- **Sources:**
  - [Fortnow blog: Impagliazzo's five worlds](https://blog.computationalcomplexity.org/2004/06/impagliazzos-five-worlds.html)
  - [Impagliazzo 1995 (copy)](https://people.stfx.ca/tjsmith/lec/W23CSCI435/Imp95.pdf)
  - [Five worlds lecture notes](https://www.cs.mun.ca/~kol/courses/6743-w15/papers/russell-fiveworlds.pdf)
  - [UvA lecture 12](https://staff.science.uva.nl/r.dehaan/complexity2026/files/lecture12.pdf)
