# In Pessiland, every efficient function can be inverted on a noticeable fraction of inputs using one fixed coin string

- Hypothesis: #92 We live in Pessiland ([file](../../hypotheses/092-we-live-in-pessiland.md), [Lean](../../formal/H092.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [092-in-pessiland-every-efficient-function-can-be-inverted-on-a-n-try1.lean](092-in-pessiland-every-efficient-function-can-be-inverted-on-a-n-try1.lean)

## Result
Take any function f on bit strings that a polynomial-time machine computes. Then there are a polynomial-time algorithm A, a polynomial q and an exponent c with the following property. For infinitely many input lengths n ≥ 1, some single string r of length q(n) works as fixed advice: the deterministic procedure y ↦ A(1^n, y, r) finds a preimage of f(x) for at least 2^n / n^c of the 2^n inputs x of length n.

So no function is one-way, even in the weak non-uniform sense where the attacker's randomness is replaced by one hard-wired advice string for each length.

## How it follows from the hypothesis
1. Hypothesis says no one-way function exists. Apply this to f. The first condition of `IsOneWay` holds because f is computed in polynomial time. So the security condition must fail: there are a polynomial-time A, a polynomial q and a c such that for every N there is an n ≥ N, n ≥ 1, where the inversion probability over z ∈ {0,1}^(n+q(n)) is at least 1/n^c (`push_neg` on `IsOneWay`).
2. Splitting lemma. The bit string z of length n + Q is the input bits x followed by the coin bits r. The list `List.ofFn z` equals `List.ofFn x ++ List.ofFn r` (`List.ofFn_add`), so `z.take n` is x and `z.drop n` is r. Using `finSumFinEquiv`, `sumArrowEquivProdArrow` and `prodComm`, the set of successful z is in bijection with the dependent pairs (r, successful x for that r) (`subtypeProdEquivSigmaSubtype`).
3. Counting. The number of successful z is the sum over all 2^Q coin strings r of the number of x that succeed with r (`natcard_sigma`).
4. Averaging. Suppose every r succeeded on fewer than t·2^n inputs, with t = 1/n^c. Summing over the r gives fewer than t·2^n·2^Q = t·2^(n+Q) successes in total. This contradicts step 1, which says the success count is at least t·2^(n+Q). So some r succeeds on at least 2^n / n^c inputs (`avg`).
5. Take the string `List.ofFn r`, which has length q(n), as the advice for each n from step 1.

## Why the hypothesis is needed
Result says that no polynomial-time function is one-way, even against non-uniform attackers who invert only a 1/poly fraction of inputs on infinitely many lengths. Whether one-way functions exist is a central open problem. Most cryptographers believe they do, in which case Result is false. So Result cannot be proved without assuming something, and the "no one-way functions" half of Pessiland is exactly what makes it true. The averaging steps turn that assumption from randomized inversion on average into a fixed advice string that works for many inputs. The other half of the hypothesis, that NP is hard on average, is not used in the proof.

```lean
/-- Every polynomial-time computable function admits a polynomial-time algorithm that,
for infinitely many lengths `n`, with a single fixed advice string `r` of polynomial
length, inverts it on at least a `1/n^c` fraction of the inputs of length `n`. -/
def Result : Prop :=
  ∀ f : List Bool → List Bool,
    (∃ F : List (List Bool) → List Bool, PolyTime F ∧ ∀ x, F [x] = f x) →
    ∃ (A : List (List Bool) → List Bool) (q : Polynomial ℕ) (c : ℕ), PolyTime A ∧
      ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧ ∃ r : List Bool, r.length = q.eval n ∧
        (2 : ℝ) ^ n / (n : ℝ) ^ c ≤
          (Nat.card {x : Fin n → Bool //
            f (A [unary n, f (List.ofFn x), r]) = f (List.ofFn x)} : ℝ)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English statement matches Result: f is polytime computable; there exist a polytime A, a polynomial q and an exponent c; for infinitely many n ≥ 1 there is a fixed string r of length q(n); and A(1^n, f(x), r) finds a preimage for at least 2^n/n^c of the inputs x. One phrase is misleading. Result negates *strong* one-way functions only on infinitely many lengths. It does not deal with *weak* one-way functions in the usual sense. Calling it "the weak non-uniform sense" is loose wording, not a wrong formal claim. Also, A is a uniform machine and only r is advice that depends on n.
- **From the wild part.** No. Result is essentially "no one-way functions" restated. Negating `IsOneWay` gives a randomized inverter that succeeds with probability ≥ 1/n^c on infinitely many lengths. The rest is a standard averaging argument (the same one as Adleman's BPP ⊆ P/poly coin-fixing): some coin string does at least as well as the average. That only weakens the randomized inverter into one with fixed advice. The part of Pessiland that makes it wild is the *combination* of NP being hard on average with no one-way functions, and the proof never uses the "NP hard on average" half. So the hypothesis is used only through one conjunct, and only as a direct instance. The source entry itself lists "no candidate one-way function is secure" as a consequence of the hypothesis, so Result is a slightly weakened restatement of that line.
- **Novelty.** Fixing a randomized inverter's coins by averaging is textbook material (Goldreich, *Foundations of Cryptography* Vol. 1, standard uniform vs. non-uniform discussions). That "no one-way functions" means every polytime function can be inverted with noticeable probability infinitely often is the definition. The search found no paper stating this exact lemma, because it is too routine to publish as a result. Background on Pessiland and the related separations:
  - https://www.di.ens.fr/~wee/pubs/pessiland-tcc06.pdf
  - https://www.iacr.org/archive/tcc2006/38760430/38760430.pdf
  - https://blog.computationalcomplexity.org/2004/06/impagliazzos-five-worlds.html
- **Verdict.** Not worth keeping. It is a trivial consequence of one conjunct of the hypothesis.

Sources:
- [Wee, "Finding Pessiland" (TCC 2006)](https://www.di.ens.fr/~wee/pubs/pessiland-tcc06.pdf)
- [IACR TCC 2006 archive](https://www.iacr.org/archive/tcc2006/38760430/38760430.pdf)
- [Impagliazzo's Five Worlds (blog)](https://blog.computationalcomplexity.org/2004/06/impagliazzos-five-worlds.html)
