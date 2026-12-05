# In Pessiland, the sampler of a hard-on-average NP problem can itself be inverted

- Hypothesis: #92 We live in Pessiland ([file](../../hypotheses/092-we-live-in-pessiland.md), [Lean](../../formal/H092.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [092-in-pessiland-the-sampler-of-a-hard-on-average-np-problem-can-try2.lean](092-in-pessiland-the-sampler-of-a-hard-on-average-np-problem-can-try2.lean)

## Result
Some NP language L, together with a polynomial-time sampler S, forms a distributional problem that no randomized polynomial-time errorless heuristic scheme solves. That same machine S is still easy to invert when it is run on single strings. There is a polynomial-time algorithm A, a polynomial q and an exponent c with the following property. For infinitely many n ≥ 1, if A is given `1^n`, `S[x]` for a uniform x of length n, and q(n) random coins, it returns some y with `S[y] = S[x]` with probability at least `1/n^c`.

So the machine that produces the hard instances has no one-way behaviour of its own. The hardness of (L, S) does not come from S hiding its input.

## How it follows from the hypothesis
1. Split the hypothesis into its two parts. Average-case hardness of NP gives L, S and m with `InNP L`, `PolyTime S` and `¬ InAvgBPP L S m`. The second part says that no one-way function exists.
2. Take the function `f x := S [x]`. The machine S computes it, since `S [x] = f x` holds by definition. So f meets the efficiency clause of `IsOneWay`, using the same polynomial-time witness the hardness part provided.
3. No one-way functions exist, so f is not one-way. Its efficiency clause holds by step 2, so the security clause must fail. That gives a polynomial-time A, a polynomial q and an exponent c such that, for every N, the bound `prob < 1/n^c` fails for some n ≥ N with n ≥ 1.
4. Since `¬(p < 1/n^c)` is the same as `1/n^c ≤ p`, this is the inversion statement for S. Combined with L, S and m from step 1, it gives Result. The Lean proof does this contrapositive bookkeeping with `by_contra`.

## Why the hypothesis is needed
Result has two halves, and each one needs a different part of Pessiland.
- The first half claims there is an NP problem with a samplable distribution that no polynomial-time errorless heuristic solves. With no assumptions, that cannot be proved. It would separate NP from average-case BPP, and so it would give P ≠ NP. Only the average-case hardness part of the hypothesis supplies it.
- The second half says that this particular sampler can be inverted noticeably often. That only follows because one-way functions do not exist. In a world with cryptography (Cryptomania or Minicrypt), the hard sampler could be one-way.
- Both parts are used on the same object. The hardness part produces S, and only then is the no-one-way-function part applied to that S. Neither part alone gives a machine that both samples hard instances and can be inverted.

```lean
/-- Some NP language has a polynomial-time sampler whose distributional problem is not in
AvgBPP, while that very sampler, viewed as a map on single strings, can be inverted by a
probabilistic polynomial-time algorithm with probability at least `1/n^c` for infinitely
many lengths `n`. -/
def Result : Prop :=
  ∃ (L : Set (List Bool)) (S : List (List Bool) → List Bool) (m : Polynomial ℕ),
    InNP L ∧ PolyTime S ∧ ¬ InAvgBPP L S m ∧
    ∃ (A : List (List Bool) → List Bool) (q : Polynomial ℕ) (c : ℕ), PolyTime A ∧
      ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧
        1 / (n : ℝ) ^ c ≤ prob (n + q.eval n) (fun z =>
          S [A [unary n, S [z.take n], z.drop n]] = S [z.take n])
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**MATCH.** The middle paragraph of the English matches Result closely enough: there is an NP language L with a sampler S that is not in AvgBPP, and S, as a map on single strings `S[x]`, can be inverted with probability at least 1/n^c for infinitely many n. But the gloss after it claims more than Result does:
- "The machine that produces the hard instances has no one-way behaviour of its own" overclaims.
- "The hardness of (L, S) does not come from S hiding its input" also overclaims.

The hard distribution is made by running S on two strings, `S[1^n, s]` with |s| = m(n). Result only says S can be inverted on a different input format, the one-string call `S[x]` with |x| = n. Nothing in Result says the actual sampling map s ↦ S[1^n, s] can be inverted. Encoding a two-string tuple differs from encoding one string, so these are effectively two unrelated functions computed by the same machine. The English hides this by saying "that same machine," so its interpretation goes beyond the statement.

**FROM_WILD.** Result just restates the hypothesis with one value plugged in. The proof sets f := S[·], and the efficiency clause of `IsOneWay` holds by definition. "Not one-way" then directly gives the negated security clause, and Result keeps the existential witnesses from `NPHardOnAverage`. The only link between the two parts is that the same machine S appears in both. Because of the encoding mismatch above, that link carries no meaning: S could ignore single-string inputs entirely, for example by returning a constant on them, which is trivial to invert. The inversion half then holds for reasons that have nothing to do with S being a sampler. The conclusion is weaker than what the hypothesis already says: once one-way functions don't exist, every polynomial-time function can be inverted infinitely often. Nothing about how the hardness interacts with the lack of cryptography is used.

**NOVELTY.** "No one-way functions ⇒ every poly-time function, in particular every sampler, can be weakly inverted infinitely often" is standard. It follows from the definition plus the Impagliazzo–Luby result that weak and strong one-way functions are equivalent. It is also the basis of the Pessiland literature, including Impagliazzo–Levin '90 and recent work by Liu and Pass. My search found the background below but no separate statement of this exact corollary, which is to be expected for an unpacking of the definition.

Search query: "Impagliazzo Levin no one-way functions implies every polynomial-time samplable distribution can be inverted Pessiland".

Sources:
- [Impagliazzo, "A Personal View of Average-Case Complexity" (five worlds)](https://people.stfx.ca/tjsmith/lec/W23CSCI435/Imp95.pdf)
- [Russell Impagliazzo, five worlds notes](https://www.cs.mun.ca/~kol/courses/6743-w15/papers/russell-fiveworlds.pdf)
- [Bogdanov–Trevisan, Average-Case Complexity survey](https://arxiv.org/pdf/cs/0606037)
- [ECCC TR23-152](https://eccc.weizmann.ac.il/report/2023/152/download)
- [ECCC TR24-085 (Liu–Pass)](https://eccc.weizmann.ac.il/report/2024/085/download)
- [Levin, samplable distributions note](https://www.cs.bu.edu/fac/lnd/pdf/samp.pdf)

**Verdict:** not worth keeping.
