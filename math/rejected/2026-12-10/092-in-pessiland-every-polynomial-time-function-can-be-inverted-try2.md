# In Pessiland, every polynomial-time function can be inverted infinitely often by a deterministic machine with a fixed advice string

- Hypothesis: #92 We live in Pessiland ([file](../../hypotheses/092-we-live-in-pessiland.md), [Lean](../../formal/H092.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [092-in-pessiland-every-polynomial-time-function-can-be-inverted-try2.lean](092-in-pessiland-every-polynomial-time-function-can-be-inverted-try2.lean)

## Result
Take any polynomial-time function F on bit strings. Then there is a polynomial-time machine A, a polynomial q and an exponent c with the following property. For infinitely many lengths n, there is a single string r of length q(n) such that the deterministic procedure x ↦ A(1^n, F(x), r), with r held fixed, finds a preimage of F(x) for at least a 1/n^c fraction of all inputs x of length n.

So inverting F needs no fresh randomness on these lengths. One polynomial-length advice string per length works for a noticeable fraction of all inputs at once.

## How it follows from the hypothesis
1. **Use the no-one-way-function half.** Pessiland says no one-way function exists. Apply this to f(x) = F[x]. Its efficiency clause holds because F itself is polynomial time. So f is not one-way: there are a polynomial-time A, a polynomial q and an exponent c such that for infinitely many n, A inverts f(x) with probability at least 1/n^c. The probability is over a joint random string z = x ++ r of length n + q(n).
2. **Argue by contradiction.** Suppose the Result fails for this (A, q, c). Then for all large n and every fixed coin string r of length q(n), the fraction of x that A(1^n, F(x), r) inverts is less than 1/n^c.
3. **Split the joint string (counting lemma `card_split`).** Encode bit vectors of length n + m as pairs, using `Fin.append`. Since `List.ofFn (Fin.append a b) = List.ofFn a ++ List.ofFn b`, the take/drop split of z is exactly the pair (x, r). Regroup the pairs as a sigma type indexed by r. The result: the number of good z equals the sum over all r in {0,1}^m of the number of good x for that r.
4. **Average (lemma `split_lt`).** By step 2, each of the 2^m terms is less than (1/n^c)·2^n. So the total is less than 2^m·2^n·(1/n^c). The joint success probability is therefore less than 1/n^c. This holds for all large n, which contradicts step 1.

## Why the hypothesis is needed
The Result fails if one-way functions exist. A strong one-way function F can be inverted only with negligible probability by every uniform polynomial-time inverter that gets fresh coins. The Result instead hands such an inverter a fixed advice string that succeeds on a 1/n^c fraction of inputs, for infinitely many n. That is a nonuniform inverter with noticeable success, and standard candidate one-way functions are not believed to admit one.

So the Result is a strengthening of "no one-way functions", from randomized inverters to fixed-coin inverters. It comes from the Pessiland half "one-way functions do not exist", and the averaging argument is where the extra content comes from. Only that half of the hypothesis is used. The average-case hardness half plays no role in the proof.

```lean
/-- Every polynomial-time function admits, for infinitely many lengths `n`, a fixed coin
string `r` of length `q n` that makes a single polynomial-time inverter succeed on at least
a `1 / n ^ c` fraction of all inputs of length `n`. -/
def Result : Prop :=
  ∀ F : List (List Bool) → List Bool, PolyTime F →
    ∃ (A : List (List Bool) → List Bool) (q : Polynomial ℕ), PolyTime A ∧
      ∃ c : ℕ, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧
        ∃ r : List Bool, r.length = q.eval n ∧
          1 / (n : ℝ) ^ c ≤ prob n (fun x => F [A [unary n, F [x], r]] = F [x])
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English result statement says the same thing as the Lean `Result`. Both say: for every polytime F there exist a polytime A, a polynomial q and an exponent c such that, for infinitely many n, some fixed r of length q(n) inverts F on at least a 1/n^c fraction of length-n inputs. One part of the English goes beyond Lean. The "Why the hypothesis is needed" section says the Result *fails* if one-way functions exist, and that is not established. `IsOneWay` only gives security against uniform inverters with fresh coins. It does not rule out a uniform A plus a per-length advice string r. So one-way functions existing does not refute `Result`. That sentence is commentary, not the stated claim, which is why MATCH is still YES. The claim should be removed.
- **From the wild part.** Pessiland's wild content is the *combination*: NP is hard on average and yet there are no one-way functions. The proof drops `NPHardOnAverage` entirely. It uses only the conjunct ¬∃ one-way function, applied directly to f = F[·]. Negating `IsOneWay` already gives a uniform inverter (A, q, c) that succeeds with probability ≥ 1/n^c over the joint string x++r, for infinitely many n. The only remaining step is "some r is at least as good as the average over r". That is the standard averaging argument for fixing coins (as in Adleman / BPP ⊆ P/poly), and it is trivial. So the Result is a near-restatement of one half of the hypothesis, specialised to nonuniform advice. It is weaker than the hypothesis half it comes from, and it says nothing specific about Pessiland. The same argument works in Heuristica or Algorithmica, or anywhere there are no one-way functions.
- **Novelty.** Turning a randomized inverter into a fixed-coin/advice inverter by averaging is folklore. It is a textbook move in Goldreich's *Foundations of Cryptography*, for example, and inverters built from "no one-way functions" routinely get the same treatment in the meta-complexity literature. Search query: "no one-way functions implies infinitely often inverter fixed random coins nonuniform averaging argument". It found no paper stating this exact lemma, but the step is standard and too trivial to state on its own. Related sources: [arXiv 2409.12744](https://arxiv.org/pdf/2409.12744), [ECCC 2023/035](https://eccc.weizmann.ac.il/report/2023/035/download), [ECCC 2023/100](https://eccc.weizmann.ac.il/report/2023/100/download), [CACM highlight (Liu–Pass)](https://cacm.acm.org/?p=227276), [Eurocrypt 2022](https://iacr.org/archive/eurocrypt2022/132760045/132760045.pdf).
- **Verdict.** Not worth keeping. It is a decorative use of half the hypothesis plus one averaging step, and the commentary overclaims.
