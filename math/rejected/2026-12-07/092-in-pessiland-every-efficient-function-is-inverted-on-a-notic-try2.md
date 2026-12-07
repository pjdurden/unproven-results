# In Pessiland every efficient function is inverted on a noticeable fraction of inputs by a fixed-advice deterministic algorithm

- Hypothesis: #92 We live in Pessiland ([file](../../hypotheses/092-we-live-in-pessiland.md), [Lean](../../formal/H092.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [092-in-pessiland-every-efficient-function-is-inverted-on-a-notic-try2.lean](092-in-pessiland-every-efficient-function-is-inverted-on-a-notic-try2.lean)

## Result
Assume Pessiland. Take any function f that is computable in polynomial time. Then there are a polynomial-time algorithm A, a polynomial q and a constant c with the following property. For infinitely many input lengths n there is one coin string r of length q(n), fixed in advance, such that the deterministic procedure x ↦ A(1^n, f(x), r) finds a preimage of f(x) for at least a 1/n^c fraction of all inputs x of length n.

So in Pessiland no efficiently computable function is hard to invert on almost all inputs, even for inverters that use no randomness at all beyond one polynomial-length advice string per length.

## How it follows from the hypothesis
1. Apply the hypothesis "no one-way function exists" to f. Since f is computable in polynomial time, the inverter condition must fail. This gives a polynomial-time A, a polynomial q and a constant c such that, for infinitely many n ≥ 1, A inverts f on a uniformly random string z of length n + q(n) with probability at least 1/n^c. Here z is split into the input x = z.take n and the coins z.drop n.
2. Splitting the string: for z : Fin (n+m) → Bool, `List.ofFn z` is the list of the first n bits followed by the list of the last m bits. So `take n` gives the input part and `drop n` gives the coin part (`ofFn_split`, `take_split`, `drop_split`).
3. Fibre counting (`card_split`): group the successful z by their coin part r. The map z ↦ (first n bits of z) is injective on each fibre and sends it into the set of inputs x on which A succeeds with coins r. So the number of successes is at most Σ_r #{x : A inverts f(x) with coins r}.
4. Averaging (`averaging`, `contra_aux`): suppose every r has n^c · #{x : success with r} < 2^n. Summing over all 2^m coin strings gives n^c · (number of successes) < 2^(n+m). Step 1 says the number of successes is at least 2^(n+m)/n^c. These contradict each other, so some fixed r reaches the bound.

## Why the hypothesis is needed
The Result says that every polynomial-time function, including every standard candidate (subset sum, multiplication of primes, lattice-based functions), can be inverted on a noticeable fraction of inputs, infinitely often, by a polynomial-time algorithm with polynomial advice. This is the "no cryptography" half of Pessiland: it rules out one-way functions even in a weak, average-over-inputs sense. Nobody can prove it unconditionally, because that would break every candidate one-way function. The steps from the hypothesis to the Result (splitting the random string, injecting fibres, averaging) are carried out in full in the Lean proof. The Result does not use the hard-on-average NP half of Pessiland.

```lean
/-- `f` is computable in polynomial time as a one-argument function. -/
def EfficientlyComputable (f : List Bool → List Bool) : Prop :=
  ∃ F : List (List Bool) → List Bool, PolyTime F ∧ ∀ x, F [x] = f x

def Result : Prop :=
  ∀ f : List Bool → List Bool, EfficientlyComputable f →
    ∃ (A : List (List Bool) → List Bool) (q : Polynomial ℕ) (c : ℕ), PolyTime A ∧
      ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧ ∃ r : Fin (q.eval n) → Bool,
        (2 ^ n : ℝ) ≤ (n : ℝ) ^ c * (Nat.card {x : Fin n → Bool //
          f (A [unary n, f (List.ofFn x), List.ofFn r]) = f (List.ofFn x)} : ℝ)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match:** The Lean Result says what the "## Result" section says: there are A, q and c with A polynomial-time; for infinitely many n ≥ 1 there is a fixed coin string r of length q(n) such that 2^n ≤ n^c · #{x : A(1^n, f(x), r) inverts f(x)}. The quantifier order fits "fixed in advance per length". One small overstatement sits in the commentary, not in the Result: "rules out one-way functions even in a weak … sense". The Result only negates *strong* OWFs, meaning it gives 1/poly inversion infinitely often. Ruling out weak OWFs needs Yao's amplification, which is not proved here.
- **From_wild:** This is a restatement, not a consequence of the wild part. The Result is just the negated `IsOneWay f` for an efficiently computable f, unfolded into "∃ A q c, infinitely often success ≥ 1/n^c". That is followed by the textbook averaging step that fixes the coins (the best r does at least as well as the average). The proof also admits it never uses `NPHardOnAverage`, which is the half that makes Pessiland "wild" (the combination). The Result therefore holds in any world without OWFs (Algorithmica, Heuristica, Pessiland alike). It is only a special case of the second conjunct, plus a routine derandomization. The added content (fixing randomness by averaging, or non-uniform advice) is folklore; see e.g. Goldreich, *Foundations of Cryptography* Vol. 1, where OWFs secure against non-uniform adversaries come from the same averaging argument.
- **Novelty search:** I searched "Pessiland no one-way functions … invertible infinitely often … averaging fix random coins". The results only gave standard background: inversion infinitely often with 1/poly probability is exactly what "no OWF" means, as in Hirsch–Itsykson's i.o.-OWF paper and the Liu–Pass line of work. Nothing suggests the averaging step is new, and it is textbook.
- **Verdict:** not worth keeping. It is the definition of "no OWF" negated, plus averaging over coins.

Sources:
- [Hirsch–Itsykson, An infinitely-often one-way function based on an average-case assumption (AMS)](https://www.ams.org/spmj/2010-21-03/S1061-0022-10-01103-9/)
- [ECCC 2007/117](https://eccc.weizmann.ac.il/report/2007/117/download)
- [ECCC 2024/085](https://eccc.weizmann.ac.il/report/2024/085/download)
- [J. Cryptology 2024 (Springer)](https://link.springer.com/article/10.1007/s00145-024-09518-1)
- [Fortnow's blog, Impagliazzo's five worlds](https://blog.computationalcomplexity.org/2004/06/impagliazzos-five-worlds.html)
