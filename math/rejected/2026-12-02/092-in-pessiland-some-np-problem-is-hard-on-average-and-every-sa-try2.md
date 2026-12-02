# In Pessiland some NP problem is hard on average, and every sampler that makes it hard can be weakly inverted

- Hypothesis: #92 We live in Pessiland ([file](../../hypotheses/092-we-live-in-pessiland.md), [Lean](../../formal/H092.lean))
- Date: 2026-12-02
- Status: REJECTED
- Lean: [092-in-pessiland-some-np-problem-is-hard-on-average-and-every-sa-try2.lean](092-in-pessiland-some-np-problem-is-hard-on-average-and-every-sa-try2.lean)

## Result
There is a language L in NP with these two properties:

1. **L is hard on average.** For some polynomial-time sampler S (and seed length m), the distributional problem (L, S) has no randomized errorless heuristic scheme.
2. **No sampler that makes L hard is one-way.** Take any polynomial-time sampler S' under which L is hard on average. Then the map x ↦ S'[x] can be weakly inverted infinitely often. Concretely, there are:
   - a polynomial-time randomized algorithm A,
   - a polynomial q bounding A's coins,
   - an exponent c,

   such that for infinitely many n ≥ 1, A, given `1^n` and S'[x] for a uniform x of length n, returns a preimage with probability at least 1/n^c.

So the average-case hardness of L never comes from a one-way sampler.

## How it follows from the hypothesis
1. Unfold `Hypothesis` into its two parts: `NPHardOnAverage` and "no one-way function exists". The first part gives L, S and m with `InNP L`, `PolyTime S` and `¬ InAvgBPP L S m`. These satisfy the existence clause of Result.
2. Now take any sampler S' with `PolyTime S'` under which L is hard. Suppose, for contradiction, that x ↦ S'[x] is not weakly invertible.
3. Then x ↦ S'[x] is one-way:
   - **Easy to compute.** S' itself computes it, so the polynomial-time clause of `IsOneWay` holds with F = S'.
   - **Hard to invert.** Take any inverter A, coin bound q and exponent c. Unwinding the negated weak-invertibility statement one quantifier at a time gives a threshold N. Past N, A's success probability is strictly below 1/n^c. This is exactly the hardness clause of `IsOneWay`.
4. Step 3 contradicts the second part of the hypothesis. So S' is weakly invertible.

## Why the hypothesis is needed
Result needs both parts of the hypothesis.

- **The first part.** The existence clause states that NP is hard on average under a samplable distribution. That is open, and it fails in Algorithmica and Heuristica.
- **The second part.** The universal clause covers every sampler under which L is hard. Padding cannot meet it. Padding only makes one chosen sampler easy to invert, and that does not stop L from also being hard under a different, one-way sampler. In Minicrypt or Cryptomania such a sampler is easy to build: a sampler that makes L hard can carry a one-way function's output as an ignored extra component. So the universal clause needs "no one-way functions", the part that defines Pessiland. In Algorithmica and Heuristica the existence clause fails instead.

```lean
/-- `f` is weakly invertible infinitely often: some polynomial-time randomized algorithm,
given `1^n` and `f x` for uniform `x` of length `n`, finds a preimage with probability
at least `1/n^c` for infinitely many `n ≥ 1`. -/
def WeaklyInvertible (f : List Bool → List Bool) : Prop :=
  ∃ (A : List (List Bool) → List Bool) (q : Polynomial ℕ), PolyTime A ∧
    ∃ c : ℕ, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧
      1 / (n : ℝ) ^ c ≤ prob (n + q.eval n) (fun z =>
        f (A [unary n, f (z.take n), z.drop n]) = f (z.take n))

/-- Some NP language is hard on average under a samplable distribution, and every
polynomial-time sampler under which it is hard on average is weakly invertible. -/
def Result : Prop :=
  ∃ L : Set (List Bool), InNP L ∧
    (∃ (S : List (List Bool) → List Bool) (m : Polynomial ℕ), PolyTime S ∧ ¬ InAvgBPP L S m) ∧
    ∀ (S : List (List Bool) → List Bool) (m : Polynomial ℕ), PolyTime S →
      ¬ InAvgBPP L S m → WeaklyInvertible (fun x => S [x])
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **FROM_WILD ,  the result is the hypothesis restated.** The second part of Result just negates `IsOneWay` for one function, x ↦ S'[x]. That function is poly-time because S' is, so "not one-way" means exactly `WeaklyInvertible`: you flip ∀c ∃N ∀n into ∃c ∀N ∃n, nothing more. The condition `¬ InAvgBPP L S' m` is never used. The conclusion holds for every poly-time S', hard or not. The link between L and S' is just decoration. The first part of Result (∃L, S, m with `InNP L ∧ PolyTime S ∧ ¬InAvgBPP L S m`) is `NPHardOnAverage` copied word for word. So Result is the hypothesis's two conjuncts restated, with the second one narrowed to the family x ↦ S'[x]. It shows no consequence of Pessiland, only that the definitions match. The "why the hypothesis is needed" section argues that the universal clause needs ¬OWF. That only confirms the clause *is* ¬OWF in a different form.
- **MATCH ,  the English overclaims.** In `InAvgBPP` the sampler is run as s ↦ S'[1^n, s], a list with two entries. What `WeaklyInvertible` inverts is x ↦ S'[x], a list with one entry, which has nothing to do with how S' samples. So the headline ("every sampler that makes it hard can be weakly inverted") and "the average-case hardness of L never comes from a one-way sampler" both misdescribe Result. Result never inverts the sampling map. The body does say "the map x ↦ S'[x]", but the framing claims more than that. Under "if unsure, NO", this is NO.
- **NOVELTY.** That ¬OWF makes every poly-time function weakly invertible infinitely often is a textbook fact. It is the definition negated and doesn't even need Yao amplification. The real open question is whether average-case hardness of NP yields OWFs, i.e. ruling out Pessiland. That is the topic of Impagliazzo's survey and of Wee's TCC'06 paper, and this result does nothing with it. Search: "Pessiland one-way functions … samplable distribution invertible average-case hard NP Impagliazzo Levin". It confirmed the framing, and none of the results stated a nontrivial version of this result.
- **Verdict:** don't keep it.

Sources:
- [Impagliazzo, A Personal View of Average-Case Complexity (five worlds)](https://www.cs.columbia.edu/~tal/3261/Impagliazzo5worlds.pdf)
- [Wee, Finding Pessiland (TCC 2006)](https://www.di.ens.fr/~wee/pubs/pessiland-tcc06.pdf)
- [IACR TCC 2006 archive](https://www.iacr.org/archive/tcc2006/38760430/38760430.pdf)
- [J. Cryptology 2024 intro on OWF vs. average-case hardness](https://link.springer.com/article/10.1007/s00145-024-09518-1)
- [Russell, five worlds notes](https://www.cs.mun.ca/~kol/courses/6743-w15/papers/russell-fiveworlds.pdf)
