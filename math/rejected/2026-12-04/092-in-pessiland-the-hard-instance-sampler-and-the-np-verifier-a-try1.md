# In Pessiland, the hard-instance sampler and the NP verifier are both invertible on infinitely many lengths

- Hypothesis: #92 We live in Pessiland ([file](../../hypotheses/092-we-live-in-pessiland.md), [Lean](../../formal/H092.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [092-in-pessiland-the-hard-instance-sampler-and-the-np-verifier-a-try1.lean](092-in-pessiland-the-hard-instance-sampler-and-the-np-verifier-a-try1.lean)

## Result
There are an NP language L, a polynomial-time sampler S and a polynomial sample length m with these properties:

1. The distributional problem (L, S) is not in AvgBPP.
2. The map x ↦ S[x], meaning the sampler itself run on a single input string, can be inverted. Some probabilistic polynomial-time inverter A, together with some exponent c, finds a preimage with probability at least 1/n^c on infinitely many input lengths n.
3. L has a polynomial-time verifier V with a polynomial witness bound p, and the map x ↦ V[x] can be inverted in the same sense.

So the machine that produces the hard instances has no cryptographic strength. The same holds for the machine that checks witnesses. The hardness is still real: no randomized errorless heuristic scheme solves (L, S).

## How it follows from the hypothesis
1. Unfolding `IsOneWay` gives a lemma. If a function f has a polynomial-time implementation F with F[x] = f x, and f is not one-way, then f is invertible infinitely often. That means there are a polynomial-time A, a polynomial q and an exponent c such that for every N there is some n ≥ max(N, 1) where the inversion probability is at least 1/n^c. This is the negation of the one-way inequality, carried out one quantifier at a time.
2. From `NPHardOnAverage` take L, S and m with `InNP L`, `PolyTime S` and `¬ InAvgBPP L S m`. From `InNP L` take the verifier V and the polynomial p.
3. The function x ↦ S[x] has the implementation F = S, and `PolyTime S` holds. The second half of the hypothesis says no one-way function exists, so this function is not one-way. By step 1 it is invertible infinitely often.
4. The same argument with F = V and `PolyTime V` shows x ↦ V[x] is invertible infinitely often.
5. Putting L, S, m, V and p together with these facts gives `Result`.

## Why the hypothesis is needed
`Result` requires an NP problem with a samplable distribution that is provably not in AvgBPP. Proving that outright would show average-case hardness of NP, which is open and implies P ≠ NP. The invertibility clauses use the other half of the hypothesis. They say the specific hard sampler and verifier are not one-way. Without "no one-way functions" there is no reason this should hold for the machines that witness hardness. In Heuristica or Cryptomania, for example, the same S could well be one-way. Neither half alone gives the statement.

```lean
/-- `f` can be inverted infinitely often with non-negligible probability: some
probabilistic polynomial-time inverter succeeds with probability at least `1/n^c`
for infinitely many input lengths `n`. -/
def InvertibleIO (f : List Bool → List Bool) : Prop :=
  ∃ (A : List (List Bool) → List Bool) (q : Polynomial ℕ) (c : ℕ), PolyTime A ∧
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧
      1 / (n : ℝ) ^ c ≤ prob (n + q.eval n) (fun z =>
        f (A [unary n, f (z.take n), z.drop n]) = f (z.take n))

/-- Some NP language with a samplable distribution is hard on average, while both its
sampler and its verifier, run on single strings, are invertible infinitely often. -/
def Result : Prop :=
  ∃ (L : Set (List Bool)) (S : List (List Bool) → List Bool) (m : Polynomial ℕ),
    InNP L ∧ PolyTime S ∧ ¬ InAvgBPP L S m ∧ InvertibleIO (fun x => S [x]) ∧
    ∃ (V : List (List Bool) → List Bool) (p : Polynomial ℕ), PolyTime V ∧
      (∀ x, x ∈ L ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧ V [x, w] = [true]) ∧
      InvertibleIO (fun x => V [x])
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **What the proof does.** It pulls L, S, m, V and p out of `NPHardOnAverage`, then applies "no OWF" to two particular functions. That is just unpacking and instantiating the hypothesis. The "invertible infinitely often" step is only the negation of `IsOneWay` with the quantifiers pushed through.
- **The "no OWF" half isn't needed (fatal flaw).** In this formalization, `InAvgBPP` only ever calls `S` on two-part inputs `[unary n, s]`. `InNP` only calls `V` on `[x, w]`. Neither looks at what `S [x]` or `V [x]` does on a single string. So take any hard (L, S, m) given by `NPHardOnAverage` and change S and V to output `[]` on one-part inputs, leaving everything else the same. The new S and V are still polynomial-time, the two-part behavior is unchanged, and the hardness and the NP verifier still hold. Both maps are now constant, and a constant map is inverted with probability 1 at every length. So `NPHardOnAverage → Result` holds without "no OWF", which contradicts the write-up's "Neither half alone gives the statement". The invertibility clauses come from a modelling artifact about how a multi-input function behaves on one input. They are not a property of the machine that makes hard instances.
- **Mismatch between the English and Lean.** The formal points 1–3 do copy the Lean literally. But the English then says "the machine that produces the hard instances has no cryptographic strength". The Lean says nothing about the actual sampling map (n, s) ↦ S[1^n, s], or about (x, w) ↦ V[x, w], so the English promises more than the statement gives.
- **Novelty.** Even if it were patched to use the real sampler, it would just restate Pessiland. "No one-way functions" already means every polynomial-time function, sampler included, is invertible infinitely often. Building a one-way function from a hard sampler is standard background; Impagliazzo–Levin, and Wee's "Pessiland" (TCC'06) study the sampler-to-OWF connection.
- **Searches.** One query: "Pessiland hard-on-average NP sampler invertible no one-way functions Impagliazzo Levin". Relevant hits: [Wee, Pessiland TCC'06](https://www.di.ens.fr/~wee/pubs/pessiland-tcc06.pdf), [IACR TCC 2006 archive](https://www.iacr.org/archive/tcc2006/38760430/38760430.pdf), [ECCC 2009/143](https://eccc.weizmann.ac.il/report/2009/143/download), [Impagliazzo–Levin (BU)](https://www.cs.bu.edu/fac/lnd/pdf/samp.pdf), [Springer J. Cryptology 2024](https://link.springer.com/article/10.1007/s00145-024-09518-1). The other results weren't relevant: [par.nsf.gov](https://par.nsf.gov//servlets/purl/10233401), [ECCC 2026/052](https://eccc.weizmann.ac.il/report/2026/052/download), [Eurocrypt 2022](https://iacr.org/archive/eurocrypt2022/132760045/132760045.pdf), [arXiv 2606.27139](https://arxiv.org/pdf/2606.27139), [ePrint 2026/1834](https://eprint.iacr.org/2026/1834.pdf).
- **Verdict:** discard.
