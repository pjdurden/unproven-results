# Pessiland makes the same NP language hard on average but solvable on every planted distribution

- Hypothesis: #92 We live in Pessiland ([file](../../hypotheses/092-we-live-in-pessiland.md), [Lean](../../formal/H092.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [092-pessiland-makes-the-same-np-language-hard-on-average-but-sol-try2.lean](092-pessiland-makes-the-same-np-language-hard-on-average-but-sol-try2.lean)

## Result
Some NP language L has both of the following properties.

1. L is hard on average. For some polynomial-time sampler S, no randomized errorless heuristic scheme handles L on the distribution S produces.
2. L is not hard on any planted distribution. Take any polynomial-time verifier V for L (with any witness-length polynomial p). Take any polynomial-time generator G that plants solutions, meaning every seed r is a valid, length-bounded witness for the instance G[r] it generates. Then some probabilistic polynomial-time solver, given 1^n and G[r] for a uniform seed r of length n, returns a witness that V accepts. It succeeds with probability at least 1/n^c for infinitely many n.

So the very language that is hard on average cannot be turned into hard puzzles with known solutions. Its hardness cannot be used to plant a secret.

## How it follows from the hypothesis
1. Split the hypothesis. The first half gives L, a sampler S, a polynomial m, a proof that L is in NP, polynomial-time computability of S, and ¬ InAvgBPP L S m. These directly give the first two parts of Result.
2. Fix a polynomial-time verifier V for L, a polynomial p, and a polynomial-time planted generator G. The function x ↦ G[x] is computed in polynomial time by G itself, so the first clause of `IsOneWay` holds for it.
3. The second half of the hypothesis says no one-way function exists. So the inversion clause must fail for x ↦ G[x]. Pushing the negation through gives a polynomial-time inverter A, a coin polynomial q and an exponent c. For every N there is an n ≥ N, with n ≥ 1, where A finds some r' with G[r'] = G[r] with probability at least 1/n^c.
4. Whenever inversion succeeds, the output r' is a witness for the original instance. Planting gives V[G[r'], r'] = [true], and G[r'] = G[r], so V[G[r], r'] = [true].
5. Probability is monotone (`prob_mono`, a cardinality comparison of subtypes). So the success probability of the solver is at least the inversion probability, which is at least 1/n^c at those infinitely many n.

## Why the hypothesis is needed
Each half does separate work, and Result needs both.

- **The first half.** Only the average-case hardness half supplies a language that is provably hard on average under a samplable distribution, and that is open.
- **The second half.** If one-way functions exist, a planted sampler whose instances are hard to solve can exist too: take G to output f(r) for a one-way f with seed r as witness. So the solvability clause is not provable without the "no one-way functions" half.

The content is the Pessiland gap. Hardness exists, but it can never be paired with a hidden solution. One honest caveat: the solvability clause in step 3 is proved for every polynomial-time verifier. It does not use the fact that V verifies L; that link only fixes which language the statement is about.

```lean
/-- `G` is a planted sampler for the verifier `V` with witness bound `p`: every seed `r`
is a length-bounded accepted witness for the instance `G [r]` it generates. -/
def PlantedFor (V : List (List Bool) → List Bool) (p : Polynomial ℕ)
    (G : List (List Bool) → List Bool) : Prop :=
  ∀ r : List Bool, r.length ≤ p.eval (G [r]).length ∧ V [G [r], r] = [true]

/-- Some probabilistic polynomial-time solver, given `1^n` and the instance generated from
a uniform seed of length `n`, outputs a witness accepted by `V` with probability at least
`1/n^c`, for infinitely many `n`. -/
def SolvedInfinitelyOften (V G : List (List Bool) → List Bool) : Prop :=
  ∃ (A : List (List Bool) → List Bool) (q : Polynomial ℕ) (c : ℕ), PolyTime A ∧
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧
      1 / (n : ℝ) ^ c ≤ prob (n + q.eval n) (fun z =>
        V [G [z.take n], A [unary n, G [z.take n], z.drop n]] = [true])

/-- Some NP language is hard on average under a samplable distribution, yet every
polynomial-time planted sampler for any of its verifiers is solved with noticeable
probability infinitely often. -/
def Result : Prop :=
  ∃ L : Set (List Bool), InNP L ∧
    (∃ (S : List (List Bool) → List Bool) (m : Polynomial ℕ),
      PolyTime S ∧ ¬ InAvgBPP L S m) ∧
    ∀ (V : List (List Bool) → List Bool) (p : Polynomial ℕ), PolyTime V →
      (∀ x, x ∈ L ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧ V [x, w] = [true]) →
      ∀ G : List (List Bool) → List Bool, PolyTime G → PlantedFor V p G →
        SolvedInfinitelyOften V G
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**1. MATCH.** The English describes Result accurately. Result has three parts: L is in NP, L is hard on average under some samplable S, and every polynomial-time planted generator G for any polynomial-time verifier V of L is solved with probability at least 1/n^c for infinitely many n. The phrase "the very language that is hard on average cannot be turned into hard puzzles" is fair as a reading. The write-up also admits that the solvability clause never uses the fact that V verifies L.

**2. FROM_WILD: NO.** Result is the hypothesis restated with almost no change.
- **Hardness clause:** this is the first conjunct, `NPHardOnAverage`, copied verbatim.
- **Solvability clause:** this is ¬∃OWF unfolded for the single function x ↦ G[x]. The only extra step is the one-line remark that a preimage of a planted instance is a witness, plus `prob_mono`.
- **Language tie-in:** the link to L is decorative. The clause holds for every polynomial-time V and planted G, whatever language they relate to. So Result is "average-case hardness for L" plus "every polynomial-time function is invertible infinitely often", with L attached to the second part artificially.
- **No synergy:** the two halves never interact, and nothing beyond the hypothesis's own content plus a trivial observation is derived.

**3. NOVELTY: KNOWN.** That hard solved (planted) NP instances can't exist without one-way functions is a standard folklore observation. It goes back to Impagliazzo's 1995 "five worlds" paper and to Impagliazzo–Levin (1990) on generating hard NP instances. In Pessiland, efficient algorithms can produce hard instances but not hard instances together with their solutions. The Wee TCC'06 paper on Pessiland attributes to Impagliazzo–Luby the result that sampling hard NP instances together with a witness is impossible there, because doing so would give one-way functions. I couldn't confirm the exact theorem wording, because the search snippet was cut off.

Searched for: "Impagliazzo Pessiland cannot generate hard solved instances one-way functions equivalent hard planted NP instances".

Sources:
- [Wee, Pessiland TCC'06](https://www.di.ens.fr/~wee/pubs/pessiland-tcc06.pdf)
- [TCC 2006 archive copy](https://www.iacr.org/archive/tcc2006/38760430/38760430.pdf)
- [Impagliazzo, Five Worlds](https://www.cs.columbia.edu/~tal/3261/Impagliazzo5worlds.pdf)
- [Russell, five worlds notes](https://www.cs.mun.ca/~kol/courses/6743-w15/papers/russell-fiveworlds.pdf)
- [J. Cryptology 2024 article](https://link.springer.com/article/10.1007/s00145-024-09518-1)

Verdict: not worth keeping.
