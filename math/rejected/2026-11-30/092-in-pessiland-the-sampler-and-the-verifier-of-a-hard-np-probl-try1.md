# In Pessiland, the sampler and the verifier of a hard NP problem can both be inverted infinitely often

- Hypothesis: #92 We live in Pessiland ([file](../../hypotheses/092-we-live-in-pessiland.md), [Lean](../../formal/H092.lean))
- Date: 2026-11-30
- Status: REJECTED
- Lean: [092-in-pessiland-the-sampler-and-the-verifier-of-a-hard-np-probl-try1.lean](092-in-pessiland-the-sampler-and-the-verifier-of-a-hard-np-probl-try1.lean)

## Result
There is an NP language L with a polynomial-time verifier V and a polynomial-time sampler S such that:
- (L, S) is not in AvgBPP. No randomized polynomial-time errorless heuristic scheme solves L on instances drawn from S.
- S, used as a one-argument function x ↦ S[x], can still be inverted by some probabilistic polynomial-time algorithm. For infinitely many input lengths n, the algorithm finds a preimage with probability at least 1/n^c, for one fixed c.
- The same holds for the verifier V, used as x ↦ V[x].

So the machines that generate the hard instances and certify the witnesses cannot hide their inputs, even though the problem they define stays hard on average.

## How it follows from the hypothesis
1. Lemma `invertible_of_polyTime`: if no one-way function exists, every polynomial-time F on tuples is "invertible infinitely often" as x ↦ F[x]. The proof is by contradiction. If F were not invertible in that sense, the function f x := F[x] would be one-way:
   - It is polynomial-time computable, with F itself as the witness (`F [x] = f x` holds by `rfl`).
   - Take any polynomial-time inverter A, polynomial q and exponent c. If there were no threshold N beyond which A's success probability stays below 1/n^c, then for every N some n ≥ N with n ≥ 1 would have success probability at least 1/n^c. That is exactly the property F was assumed to lack.
   This contradicts the assumption that no one-way function exists.
2. From `NPHardOnAverage`, take L, the sampler S, the polynomial m with ¬InAvgBPP L S m, and the verifier V and bound p that put L in NP.
3. Apply step 1 to S (polynomial-time by step 2) and to V (polynomial-time by membership in NP). Then combine everything into `Result`.

## Why the hypothesis is needed
- `Result` claims that some NP language is hard on average over a samplable distribution. That is an open problem, and it would imply P ≠ NP, so `Result` cannot be proved without assumptions.
- The average-case hardness alone is not enough either. `Result` also needs the sampler and the verifier of that same hard problem to be invertible. That part comes only from the second half of Pessiland, the absence of one-way functions.
- Under the opposite situation, where hard problems come with cryptography (Cryptomania), nothing stops the hard sampler from being one-way.

```lean
/-- `x ↦ F [x]` is inverted, with probability at least `1/n^c`, for infinitely many
lengths `n`, by a single probabilistic polynomial-time algorithm. -/
def InvertibleInfinitelyOften (F : List (List Bool) → List Bool) : Prop :=
  ∃ (A : List (List Bool) → List Bool) (q : Polynomial ℕ) (c : ℕ), PolyTime A ∧
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧
      1 / (n : ℝ) ^ c ≤ prob (n + q.eval n) (fun z =>
        F [A [unary n, F [z.take n], z.drop n]] = F [z.take n])

/-- Some NP language is hard on average for a samplable distribution, while both its
sampler and its verifier are invertible infinitely often. -/
def Result : Prop :=
  ∃ (L : Set (List Bool)) (S : List (List Bool) → List Bool) (m : Polynomial ℕ)
    (V : List (List Bool) → List Bool) (p : Polynomial ℕ),
    PolyTime V ∧
    (∀ x, x ∈ L ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧ V [x, w] = [true]) ∧
    PolyTime S ∧ ¬ InAvgBPP L S m ∧
    InvertibleInfinitelyOften S ∧ InvertibleInfinitelyOften V
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The three bullets in the English claim say what `Result` says: there is an NP language whose sampler S and verifier V are polynomial-time, (L, S) is not in AvgBPP, and both x ↦ S[x] and x ↦ V[x] are invertible infinitely often with one fixed c. One complaint: the closing gloss says the verifier "cannot hide its inputs". In fact `Result` only inverts V on one-component tuples `[x]`, but V is only meaningful on pairs `[x, w]`. So for V this is a degenerate statement about V on inputs it isn't meant for, not about witnesses. The bullets themselves are accurate, so I'm counting this as a match.
- **FROM_WILD:** NO. The proof just unpacks the definitions:
  - `invertible_of_polyTime` is the negation of `IsOneWay` with the quantifiers pushed through. `InvertibleInfinitelyOften F` is literally `¬IsOneWay (fun x => F [x])`, plus the fact that F is polynomial-time by assumption.
  - The rest takes the witnesses from `NPHardOnAverage` and applies that negation to S and V.
  - So `Result` is the two halves of `Hypothesis` placed side by side. No mathematics connects them; the hypothesis is used only by instantiation. The "Why the hypothesis is needed" section is right that you need both halves, but that holds only because the result is just the two halves restated.
- **NOVELTY:** KNOWN in substance. "No one-way functions ⇒ every polynomial-time function can be inverted with non-negligible probability for infinitely many lengns" is how Impagliazzo's Pessiland/Heuristica worlds are defined. The same goes for the standard point that a hard-instance sampler would itself give a one-way function (the function maps the sampler's coins to the instance). My search turned up nothing presenting this exact packaging as a new result, and there is nothing to present. Search: "Pessiland no one-way functions every polynomial-time computable function invertible infinitely often average-case hard NP sampler".
- **Verdict:** Not worth keeping. It is a restatement of the hypothesis's definitions.

Sources:
- [Impagliazzo's five worlds (blog)](https://blog.computationalcomplexity.org/2004/06/impagliazzos-five-worlds.html)
- [Wee, "Finding Pessiland", TCC 2006](https://www.di.ens.fr/~wee/pubs/pessiland-tcc06.pdf)
- [IACR TCC 2006 archive copy](https://www.iacr.org/archive/tcc2006/38760430/38760430.pdf)
- [NSF PAR paper on the sampler → OWF connection](https://par.nsf.gov/servlets/purl/10219729)
- [ePrint 2020/1326](https://eprint.iacr.org/2020/1326)
- [J. Cryptology 2024 article](https://link.springer.com/article/10.1007/s00145-024-09518-1)
