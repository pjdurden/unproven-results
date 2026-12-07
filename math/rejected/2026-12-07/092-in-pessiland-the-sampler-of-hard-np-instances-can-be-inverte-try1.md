# In Pessiland, the sampler of hard NP instances can be inverted by an efficient algorithm

- Hypothesis: #92 We live in Pessiland ([file](../../hypotheses/092-we-live-in-pessiland.md), [Lean](../../formal/H092.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [092-in-pessiland-the-sampler-of-hard-np-instances-can-be-inverte-try1.lean](092-in-pessiland-the-sampler-of-hard-np-instances-can-be-inverte-try1.lean)

## Result
Some NP language L, with a polynomial-time sampler S and seed-length polynomial m, is hard on average for randomized errorless heuristics. The same S, viewed as a function of a single string x ↦ S[x], can be inverted efficiently a noticeable fraction of the time. Concretely, there are a polynomial-time algorithm A, a polynomial q and an exponent c such that for infinitely many n ≥ 1, at least a 1/n^c fraction of the strings z of length n + q(n) have this property: A, given 1^n, S[z₁] (where z₁ is the first n bits of z) and the remaining bits of z, outputs a preimage of S[z₁]. Stated as a count:

2^(n+q(n)) ≤ n^c · #{ z : S[A[1^n, S[z₁], z₂]] = S[z₁] }.

So the machine that produces the hard instances cannot itself be a one-way function. Anyone can efficiently "undo" it with polynomially large success, yet the instances it produces stay hard to solve.

## How it follows from the hypothesis
1. Unpack Pessiland. This gives L ∈ NP, a polynomial-time S and a polynomial m with ¬InAvgBPP L S m, together with the fact that no one-way function exists.
2. The function f(x) = S[x] is polynomial-time computable, and S itself is the witness machine. So f satisfies the first half of `IsOneWay`.
3. Since f is not one-way, the second half must fail. Pushing the negation through gives a polynomial-time A, a polynomial q and an exponent c such that for every N there is an n ≥ N with n ≥ 1 and 1/n^c ≤ prob(n+q(n), A inverts f).
4. Unfold `prob` as K / 2^(n+q(n)), where K counts the successful random strings. Since n^c > 0 and 2^(n+q(n)) > 0, cross-multiplying gives 2^(n+q(n)) ≤ n^c · K in ℝ. Casting back gives the statement in ℕ.

## Why the hypothesis is needed
Both halves of Pessiland are used. The average-case hardness of NP supplies the triple (L, S, m), and nothing in Mathlib proves that any NP problem is hard on average (that would already imply P ≠ NP). The absence of one-way functions is what makes this particular sampler invertible. Without it, S could just as well be a one-way function, which is exactly the situation in the "Cryptomania" and "Minicrypt" worlds. The result puts the hard distribution and the invertibility of its own generator in the same place, and only Pessiland provides both.

```lean
def Result : Prop :=
  ∃ (L : Set (List Bool)) (S : List (List Bool) → List Bool) (m : Polynomial ℕ),
    InNP L ∧ PolyTime S ∧ ¬ InAvgBPP L S m ∧
    ∃ (A : List (List Bool) → List Bool) (q : Polynomial ℕ) (c : ℕ), PolyTime A ∧
      ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧
        2 ^ (n + q.eval n) ≤ n ^ c * Nat.card {z : Fin (n + q.eval n) → Bool //
          S [A [unary n, S [(List.ofFn z).take n], (List.ofFn z).drop n]] =
            S [(List.ofFn z).take n]}
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Wrong encoding, so the English overclaims.** The hard distribution in `InAvgBPP` comes from `S` run on two inputs, `S [unary n, s]`. Result instead inverts `S` run on one input, `x ↦ S [x]`. Those two inputs are encoded differently, so the inverted function and the sampler that produces the hard instances are unrelated. The English says "the machine that produces the hard instances cannot itself be a one-way function… yet the instances it produces stay hard." Result does not say that. It only says that `S` restricted to one-element tuples, a part the sampler never uses, can be inverted.
- **The second half of Pessiland does no work.** Take any (L, S, m) from `NPHardOnAverage`. Define S′ to agree with S on two-element tuples and to return `[]` on one-element tuples. S′ still runs in polynomial time, and ¬`InAvgBPP L S′ m` still holds, because `InAvgBPP` only ever calls S on `[1^n, s]`. Now every z gives S′[A[…]] = [] = S′[z₁] for any A, so the counting inequality holds with c = 0. So Result follows from `NPHardOnAverage` alone, and "no one-way functions" is decorative. The Lean proof just plugs f := S[·] into the negated `IsOneWay`. That is a one-line instantiation.
- **Even with the encoding fixed, nothing is new.** The idea that in Pessiland every polynomial-time function, a hard-instance sampler included, can be inverted with noticeable probability infinitely often is just the definition of "no one-way functions." The meaningful questions around this are Impagliazzo's five worlds and the Impagliazzo–Levin line of work on whether hard samplable distributions can exist without one-way functions. That literature is studied and the question is open. This statement adds nothing to it.
- **Search:** one query ("Pessiland no one-way functions samplable distribution hard on average invert sampler Impagliazzo Levin"). It found background on the five worlds and the Impagliazzo–Levin line, but no source stating this exact inversion argument. I'm calling it KNOWN because it is a direct unfolding of a definition from that literature, not because a source states it.

Sources:
- [Impagliazzo–Levin, "No Better Ways to Generate Hard NP Instances than Picking Uniformly at Random" (BU)](https://www.cs.bu.edu/fac/lnd/pdf/samp.pdf)
- [Wee, "Finding Pessiland" (TCC 2006)](https://www.di.ens.fr/~wee/pubs/pessiland-tcc06.pdf)
- [IACR TCC 2006 archive](https://www.iacr.org/archive/tcc2006/38760430/38760430.pdf)
- [ICALP 2024: Impagliazzo's worlds via samplable distributions](https://drops.dagstuhl.de/storage/00lipics/lipics-vol297-icalp2024/LIPIcs.ICALP.2024.110/LIPIcs.ICALP.2024.110.pdf)
- [ECCC TR23-152](https://eccc.weizmann.ac.il/report/2023/152/download)
- [ECCC TR23-100](https://eccc.weizmann.ac.il/report/2023/100/download)
- [ECCC TR09-143](https://eccc.weizmann.ac.il/report/2009/143/download)
- [arXiv cs/0606037](https://arxiv.org/pdf/cs/0606037)
- [NSF PAR 10553246](https://par.nsf.gov//servlets/purl/10553246)
- [Impagliazzo's five worlds (blog)](https://blog.computationalcomplexity.org/2004/06/impagliazzos-five-worlds.html)
