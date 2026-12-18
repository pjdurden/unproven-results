# In Pessiland the sampler of a hard-on-average NP distribution can itself be inverted

- Hypothesis: #92 We live in Pessiland ([file](../../hypotheses/092-we-live-in-pessiland.md), [Lean](../../formal/H092.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [092-in-pessiland-the-sampler-of-a-hard-on-average-np-distributio-try1.lean](092-in-pessiland-the-sampler-of-a-hard-on-average-np-distributio-try1.lean)

## Result

Some NP language L, together with a polynomial-time sampler S, is hard on average in the following explicit sense. Every randomized polynomial-time errorless heuristic A, whatever polynomial number of coins it uses, fails at some input size n and failure parameter k ≥ 1 in one of two ways:
- on some sample S(1^n; s), it gives a wrong non-empty answer with probability more than 1/4; or
- the fraction of seeds s on which it answers "don't know" with probability at least 1/4 is more than 1/k.

The same sampler S, viewed as a map on single bit strings, is not even weakly one-way. There is a polynomial-time inverter A, a polynomial q and an exponent c such that for infinitely many n ≥ 1, given 1^n and S(x) for a uniform x of length n, A finds a preimage with probability at least 1/n^c.

So the machine that produces the hard instances is polynomial-time and can be inverted infinitely often with non-negligible probability. Yet the instances it produces still cannot be solved on average.

## How it follows from the hypothesis

1. Split the hypothesis into the hard-on-average part and the no-one-way-function part. The first part gives L, S and m with `InNP L`, `PolyTime S` and `¬ InAvgBPP L S m`.
2. Hardness is made explicit (`hard_of_not_avgBPP`). Fix a polynomial-time A and a polynomial q. Suppose no pair (n, k) with k ≥ 1 shows either failure. Then for each such n and k, every sample's error probability is at most 1/4 (otherwise the first failure would occur). Likewise the mass of seeds that abstain too often is at most 1/k (otherwise the second failure would occur). Together these say exactly that `InAvgBPP L S m` holds, which contradicts step 1.
3. Every polynomial-time F gives a function x ↦ F[x] that is invertible infinitely often (`ioInvertible_of_polyTime`). F itself witnesses that this function is polynomial-time computable. So under "no one-way functions" the strong one-wayness condition has to fail. Spelled out, the failure gives an inverter A, a polynomial q and an exponent c. For every N there is some n ≥ N with n ≥ 1 at which the inverter's success probability is not below 1/n^c. That is the definition `IOInvertible`.
4. Apply step 3 to the sampler S from step 1, and combine it with step 2.

## Why the hypothesis is needed

The conclusion includes an NP language with a samplable distribution that no randomized polynomial-time errorless heuristic handles. Proving that outright would separate NP from BPP, and so P from NP, which is open. The invertibility of the sampler, for its part, follows only from the absence of one-way functions, and that is also open. Neither half can be established unconditionally with current methods. The proof only works because the hypothesis supplies the hard distribution and also takes away cryptographic hardness from every polynomial-time map, including the one that generates the hard instances.

```lean
/-- Explicit average-case hardness of `(L, S)`: every randomized polynomial-time errorless
heuristic either errs with probability above `1/4` on some sample, or abstains too often
on more than a `1/k` fraction of seeds, for some size `n` and parameter `k ≥ 1`. -/
def HardOnAverageFor (L : Set (List Bool)) (S : List (List Bool) → List Bool)
    (m : Polynomial ℕ) : Prop :=
  ∀ (A : List (List Bool) → List Bool) (q : Polynomial ℕ), PolyTime A →
    ∃ n k : ℕ, 1 ≤ k ∧
      ((∃ s : List Bool, s.length = m.eval n ∧
        1 / 4 < prob (q.eval (n + k)) (fun r =>
          A [S [unary n, s], unary n, unary k, r] ≠ answer L (S [unary n, s]) ∧
          A [S [unary n, s], unary n, unary k, r] ≠ [])) ∨
       1 / (k : ℝ) < prob (m.eval n) (fun s =>
        (1 / 4 : ℝ) ≤ prob (q.eval (n + k)) (fun r =>
          A [S [unary n, s], unary n, unary k, r] = [])))

/-- `f` can be inverted by a probabilistic polynomial-time algorithm with probability at
least `1/n^c` for infinitely many input lengths `n`. -/
def IOInvertible (f : List Bool → List Bool) : Prop :=
  ∃ (A : List (List Bool) → List Bool) (q : Polynomial ℕ) (c : ℕ), PolyTime A ∧
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧
      1 / (n : ℝ) ^ c ≤ prob (n + q.eval n) (fun z =>
        f (A [unary n, f (z.take n), z.drop n]) = f (z.take n))

/-- Some NP language has a polynomial-time sampler whose distribution is hard on average,
while the sampler itself is infinitely often invertible with noticeable probability. -/
def Result : Prop :=
  ∃ (L : Set (List Bool)) (S : List (List Bool) → List Bool) (m : Polynomial ℕ),
    InNP L ∧ PolyTime S ∧ HardOnAverageFor L S m ∧ IOInvertible (fun x => S [x])
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**Match.** The English overclaims in two places.
- **"Not even weakly one-way" is wrong.** `IOInvertible` gives an inverter that succeeds with probability at least 1/n^c for infinitely many n. That is only the negation of *strong* one-wayness. Showing a function is not weakly one-way would need inversion with probability at least 1 − 1/poly(n). (The two notions do coincide up to Yao's amplification, but Result does not state or use that.)
- **The inverted map is not the sampler as used.** Result inverts `fun x => S [x]`, which is S called on a one-element list. The hard distribution comes from `S [unary n, s]`, a two-argument call. Under `encodeTuple` these are different functions. So the line "the machine that produces the hard instances … can be inverted" misdescribes what the Lean statement says. Nothing ties the inverted function to how the instances are actually generated.

**From the wild part.** Both conjuncts are just the hypothesis rewritten.
- `HardOnAverageFor` is `¬ InAvgBPP` with the quantifiers pushed through (De Morgan).
- `IOInvertible (fun x => S [x])` is `¬ IsOneWay` applied to one specific poly-time function. The "PolyTime" half of `IsOneWay` holds trivially because S is poly-time, so negation leaves exactly the i.o.-inversion clause.
- The two conjuncts never interact. The hard language L and the invertibility of S share nothing except the symbol S, and as noted above even that link is to a different function.

So Result is the hypothesis unfolded and instantiated. It adds no mathematics on top of it.

**Novelty.** "No OWF ⇒ every poly-time computable function is i.o. invertible with noticeable probability" is the definition of a one-way function read backwards. It is standard folklore from Impagliazzo's five-worlds paper and Impagliazzo–Levin. The stronger known result is that samplers can be distributionally or universally inverted when no OWF exists. My search found nothing presenting this conjunction as new. Related material:
- [Impagliazzo–Levin, "No better ways to generate hard NP instances than picking uniformly at random"](https://www.cs.bu.edu/fac/lnd/pdf/samp.pdf)
- [Learning with distributional inverters (arXiv 2112.12340)](https://arxiv.org/pdf/2112.12340)
- [ECCC 2023/100](https://eccc.weizmann.ac.il/report/2023/100/download) (Pessiland exclusion as the open converse)
- [ECCC 2024/085](https://eccc.weizmann.ac.il/report/2024/085/download) (no i.o.-OWF ⇔ pKt computable over samplable distributions)

**Verdict:** not worth keeping. It is a decorative restatement of the hypothesis, and the English version claims more than the Lean statement proves.
