# In Pessiland, the sampler and the verifier of a hard NP problem can both be inverted infinitely often

- Hypothesis: #92 We live in Pessiland ([file](../../hypotheses/092-we-live-in-pessiland.md), [Lean](../../formal/H092.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [092-in-pessiland-the-sampler-and-the-verifier-of-a-hard-np-probl-try2.lean](092-in-pessiland-the-sampler-and-the-verifier-of-a-hard-np-probl-try2.lean)

## Result
There is an NP language L with a polynomial-time verifier V, and a polynomial-time sampler S, with the following properties:

1. **Hardness.** The distributional problem (L, S) is not in AvgBPP. No randomized polynomial-time errorless heuristic scheme solves it.
2. **The tools are weak.** The two machines that define this hard problem, the instance generator S and the witness checker V, are not one-way, not even in a weak sense. Treat each as a map on single strings (x ↦ S[x] and x ↦ V[x]). Then each has a polynomial-time probabilistic inverter. That inverter finds a preimage of f(x), for uniform x of length n, with probability at least 1/n^c for a fixed c, on infinitely many lengths n.

So the hardness of the problem cannot come from S or V being hard to invert in this sense.

## How it follows from the hypothesis
1. Unpack `NPHardOnAverage`. This gives L, S and m, a polynomial-time verifier V with bound p that defines L, the fact that S is polynomial time, and `¬ InAvgBPP L S m`.
2. Lemma `invertible_of_not_oneWay`. Take any f computed in polynomial time by some F with `F [x] = f x`, where f is not one-way. Then f has an inverter A with polynomial q and exponent c that succeeds with probability at least `1/n^c` for some n ≥ N, for every N. The proof works by contradiction through each quantifier of `IsOneWay` in turn, and the last step uses `not_lt`.
3. Apply the lemma to f = (x ↦ S[x]). It is computed by F = S itself, which is polynomial time by step 1. The second half of the hypothesis says no one-way function exists, so this f is not one-way. Step 2 then gives the inverter for S.
4. Do the same for f = (x ↦ V[x]), with F = V.
5. Put the pieces together: the verifier data, the polynomial-time property of S, the hardness, and the two inverters.

## Why the hypothesis is needed
- **The first half is needed.** Without `NPHardOnAverage` there may be no NP problem that is hard on average with a samplable distribution. Then no such L, S and V exist, and the statement can fail. The existence of a hard distributional NP problem is open, and it would itself imply P ≠ NP.
- **The second half is needed.** Without the absence of one-way functions, S or V could themselves be one-way. That is the usual expectation in Cryptomania. The inverters exist only because Pessiland rules out every one-way function.
- **Both halves apply to the same objects.** The inverters are built for the very machines that make the problem hard.

```lean
/-- `f` is infinitely-often invertible with noticeable probability: one polynomial-time
inverter and one exponent `c` such that, on infinitely many lengths `n`, the inverter finds
a preimage of `f x` (uniform `x` of length `n`) with probability at least `1/n^c`. -/
def InfOftenInvertible (f : List Bool → List Bool) : Prop :=
  ∃ (A : List (List Bool) → List Bool) (q : Polynomial ℕ) (c : ℕ), PolyTime A ∧
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧
      1 / (n : ℝ) ^ c ≤ prob (n + q.eval n) (fun z =>
        f (A [unary n, f (z.take n), z.drop n]) = f (z.take n))

/-- Some NP language with polynomial-time verifier `V` and polynomial-time sampler `S` is
hard on average, while both `S` and `V`, viewed as functions of one string, are
infinitely-often invertible with noticeable probability. -/
def Result : Prop :=
  ∃ (L : Set (List Bool)) (S : List (List Bool) → List Bool) (m : Polynomial ℕ)
    (V : List (List Bool) → List Bool) (p : Polynomial ℕ),
    PolyTime V ∧
    (∀ x, x ∈ L ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧ V [x, w] = [true]) ∧
    PolyTime S ∧ ¬ InAvgBPP L S m ∧
    InfOftenInvertible (fun x => S [x]) ∧ InfOftenInvertible (fun x => V [x])
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
**Verdict: don't keep it.** The Result is the definition of "no one-way functions" applied to two particular functions, with the hardness hypothesis copied in alongside. There's no new mathematical content.

**MATCH (NO).** The English claims more than the Lean says, in three places:
- **"not one-way, not even in a weak sense."** This is wrong. `InfOftenInvertible` is exactly ¬`IsOneWay` for a poly-time f: inversion with probability ≥ 1/n^c on infinitely many n. That only says f is not a *strong* one-way function. Saying f is not even *weakly* one-way would need inversion with probability ≥ 1 − 1/n^c for almost all n, which is a much stronger statement. The English gets this backwards.
- **"The two machines that define this hard problem."** The Result inverts x ↦ S[x], meaning S run on a one-component tuple. But the sampler actually draws instances as S[1^n, s], with two components. Inverting S on one-component inputs says nothing about the distribution that makes (L, S) hard. V is also inverted as x ↦ V[x], not on the pairs [x, w] it actually checks. Neither inverter touches the objects the hardness is about.
- **"So the hardness of the problem cannot come from S or V being hard to invert."** This interpretive conclusion is not supported, for the reason just given.

**FROM_WILD (NO).** The hypothesis is only used in an instantiated way:
- Its first conjunct is copied into the Result unchanged.
- Its second conjunct (∀f ¬OWF) is specialised to two poly-time functions and then pushed through the quantifiers (`not_lt`).
- The two halves never interact. The Result is literally (first half) ∧ (second half applied to S and V), so it is a special case of the hypothesis.
- No idea about Pessiland is used. The same argument would work for any poly-time functions at all.

**NOVELTY (KNOWN).** "Pessiland = average-case hard NP + every poly-time function is invertible (infinitely often, with noticeable probability)" is Impagliazzo's 1995 definition of the world. It is standard background in work on Pessiland, e.g. Wee, TCC 2006, and Pass–Venkitasubramaniam on TFNP hardness in Pessiland. My search found no source stating this exact instantiation, which is unsurprising: it's too trivial to be written down as a result.

Sources:
- [Wee, "On Pseudoentropy versus Compressibility / Pessiland" (TCC 2006)](https://www.di.ens.fr/~wee/pubs/pessiland-tcc06.pdf)
- [IACR TCC 2006 archive copy](https://www.iacr.org/archive/tcc2006/38760430/38760430.pdf)
- [Pass–Venkitasubramaniam, arXiv 1906.10837](https://arxiv.org/abs/1906.10837v1)
- [Quantum Pessiland, arXiv 2608.29493](https://arxiv.org/pdf/2608.29493)
- [Fortnow blog, Impagliazzo's five worlds](https://blog.computationalcomplexity.org/2004/06/impagliazzos-five-worlds.html)
