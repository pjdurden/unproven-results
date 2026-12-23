# Pessiland: a hard NP distribution exists, and every efficient function is inverted infinitely often with a fixed coin string

- Hypothesis: #92 We live in Pessiland ([file](../../hypotheses/092-we-live-in-pessiland.md), [Lean](../../formal/H092.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [092-pessiland-a-hard-np-distribution-exists-and-every-efficient-try2.lean](092-pessiland-a-hard-np-distribution-exists-and-every-efficient-try2.lean)

## Result
There is an NP language L, a polynomial-time sampler S and a seed-length polynomial m such that (L, S, m) has no randomized errorless heuristic scheme. At the same time, take any polynomial-time computable function f(x) = F[x]. There is a polynomial-time algorithm A with coin-length polynomial q, and an exponent c, with the following property. For infinitely many n, one fixed coin string r of length q(n) makes the deterministic procedure y ↦ A[1^n, y, r] output a preimage of f(x) for at least a 1/n^c fraction of all n-bit inputs x.

So in Pessiland, inverting any efficient function needs no fresh randomness: one advice string per length is enough. Meanwhile the NP distribution stays hard for randomized heuristics.

## How it follows from the hypothesis
1. Split the hypothesis into "NP is hard on average" and "no one-way function". The first half is the first conjunct of Result.
2. Fix a polynomial-time F and set f x = F[x]. F computes f, so the first clause of `IsOneWay f` holds. Since f is not one-way, the second clause must fail. Pushing the negation through gives a polynomial-time A, a polynomial q and an exponent c with this property: for infinitely many n ≥ 1, a uniform z of length n + q(n) satisfies f(A[1^n, f(z.take n), z.drop n]) = f(z.take n) with probability at least 1/n^c.
3. Splitting lemma (`splitEquiv`, `split_iff`): a function Fin (n+k) → Bool corresponds exactly to a pair (x, r) through `Fin.append`. Also `List.ofFn z = List.ofFn x ++ List.ofFn r`, so `take n` and `drop n` of that list recover x and r.
4. Counting (`card_split`): the success set over z is in bijection with a sigma type over coin strings r. So its size is the sum, over all r, of the number of x that succeed with that r.
5. Averaging (`averaging`): suppose every coin string r gave a success fraction below ε. Summing over the 2^k coin strings would push the joint success probability below ε, which contradicts step 2. So some single r reaches at least ε = 1/n^c.
6. Apply step 5 at every length n from step 2. This gives a fixed-coin inverter for each such n, which is `FixedCoinInverts F A q`.

## Why the hypothesis is needed
The first conjunct says NP is hard on average for randomized heuristics. That fails in Heuristica and Algorithmica, and it implies P ≠ NP, so it cannot be proved outright.

The second conjunct gives every polynomial-time function an inverter that works infinitely often with polynomial advice. That fails if some function is one-way even against advice, as in Minicrypt and Cryptomania. The "no one-way functions" half is exactly what provides the uniform randomized inverter, and the averaging argument turns that into a fixed-coin one.

Result therefore needs both halves of Pessiland: average-case hardness of NP together with fixed-coin invertibility of every efficient function.

```lean
/-- `A` (with coin-length polynomial `q`) inverts `x ↦ F [x]` using a single fixed coin
string per length: for some `c` and infinitely many `n`, some coin string `r` of length
`q n` makes `y ↦ A [1^n, y, r]` find a preimage for at least a `1/n^c` fraction of the
`n`-bit inputs. -/
def FixedCoinInverts (F A : List (List Bool) → List Bool) (q : Polynomial ℕ) : Prop :=
  ∃ c : ℕ, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧ ∃ r : Fin (q.eval n) → Bool,
    1 / (n : ℝ) ^ c ≤ prob n (fun x => F [A [unary n, F [x], List.ofFn r]] = F [x])

def Result : Prop :=
  (∃ (L : Set (List Bool)) (S : List (List Bool) → List Bool) (m : Polynomial ℕ),
    InNP L ∧ PolyTime S ∧ ¬ InAvgBPP L S m) ∧
  ∀ F : List (List Bool) → List Bool, PolyTime F →
    ∃ (A : List (List Bool) → List Bool) (q : Polynomial ℕ),
      PolyTime A ∧ FixedCoinInverts F A q
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: **Verdict: don't keep.** The Lean statement matches the English, but Result just repeats the hypothesis and adds a textbook averaging step.

- **Match.** The English matches `Result` clause by clause.
  - The first conjunct is NPHardOnAverage, written out in full.
  - `FixedCoinInverts` has the same meaning as the English. There is an exponent c. For infinitely many n ≥ 1 (written ∀N ∃n ≥ N), some coin string r of length q(n) inverts F on at least a 1/n^c fraction of n-bit inputs.
  - The theorem statement claims nothing extra. The section "Result therefore needs both halves of Pessiland" overclaims: the conjunction only needs each half for its own conjunct, so it shows nothing about how the two halves interact.

- **Not from the wild part.**
  - The first conjunct of Result is the first conjunct of the Hypothesis, copied word for word. The hypothesis is used here only as a restatement.
  - The second conjunct is the definition of ¬IsOneWay with the negation pushed through. The only extra step is the standard averaging argument: a randomized inverter that succeeds with probability ε has, for each length n, one fixed coin string that succeeds with probability ≥ ε.
  - So Result is a weakening of the Hypothesis. It is the hypothesis plus a routine probability lemma. It says nothing about how average-case NP hardness and the absence of one-way functions interact, and that interaction is the interesting part of Pessiland.
  - "Some inverter works infinitely often with polynomial advice" is a weaker form of "no one-way functions". It is easy to state and gets its content directly from the hypothesis.

- **Novelty.** Fixing an inverter's random coins by averaging to get a non-uniform (advice) inverter is folklore. It is the standard "randomized implies non-uniform" step in one-way-function textbooks such as Goldreich's *Foundations of Cryptography*. Pessiland itself is Impagliazzo (1995). I ran one search; it found no paper that states this exact combination, but the step is too routine to be published on its own. Related background:
  - Impagliazzo–Luby, on universal inverters when one-way functions don't exist
  - Hirsch–Itsykson, on infinitely-often one-way functions from average-case hardness

Sources:
- [Impagliazzo's five worlds (blog post)](https://blog.computationalcomplexity.org/2004/06/impagliazzos-five-worlds.html)
- [Hirsch–Itsykson, An infinitely-often one-way function based on an average-case assumption](https://www.ams.org/spmj/2010-21-03/S1061-0022-10-01103-9/)
- [The Tale of One-way Functions](https://arxiv.org/pdf/cs/0012023)
- [ECCC TR07-117](https://eccc.weizmann.ac.il/report/2007/117/download)
- [IACR Eurocrypt 2022 paper](https://iacr.org/archive/eurocrypt2022/132760045/132760045.pdf)
