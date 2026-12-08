# Pessiland rules out even subexponentially secure one-way functions, with a single inverter for all exponents

- Hypothesis: #92 We live in Pessiland ([file](../../hypotheses/092-we-live-in-pessiland.md), [Lean](../../formal/H092.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [092-pessiland-rules-out-even-subexponentially-secure-one-way-fun-try1.lean](092-pessiland-rules-out-even-subexponentially-secure-one-way-fun-try1.lean)

## Result
Take any function f on bit strings that a polynomial-time machine can compute. Then there is one probabilistic polynomial-time inverter A with the following property. For every ε > 0, there are infinitely many input lengths n where A, given 1^n and f(x) for a uniform x of length n, finds a preimage of f(x) with probability at least 2^(-n^ε).

So no polynomial-time function is one-way in the subexponential sense, where every inverter's success must eventually drop below 2^(-n^ε). The same inverter works against every ε at once.

## How it follows from the hypothesis
1. The hypothesis says no one-way function exists, so f is not one-way. f is polynomial-time computable, so the computability part of `IsOneWay f` holds. The security part must therefore fail.
2. Pushing the negation through gives a polynomial-time inverter A, a polynomial q and an exponent c. For every N there is some n ≥ N with n ≥ 1 where A's success probability is at least 1/n^c. This A and q are fixed before ε is chosen.
3. Analytic lemma (`key`): for every c and every ε > 0, we have 2^(-n^ε) ≤ 1/n^c for all large n. To prove it, set t = x^ε. Then x^c · 2^(-x^ε) = t^(c/ε) · exp(-(log 2) t). This tends to 0 because x^s · exp(-b x) → 0 (Mathlib), and x^ε → ∞. Pulling back along ℕ → ℝ, the product is below 1 for all large n, which gives the inequality.
4. Given ε and N, take M from step 3 and apply step 2 with bound max N M. This gives n ≥ N with 2^(-n^ε) ≤ 1/n^c ≤ success probability.

## Why the hypothesis is needed
Without the hypothesis, the Result is a strong open statement. It says that no subexponentially secure one-way function exists, and it applies to every polynomial-time function. Standard cryptographic assumptions predict the opposite, for example subexponential hardness of factoring or of lattice problems. So the Result cannot be proved outright. In the proof, its entire content comes from the "no one-way functions" half of Pessiland. That half is then strengthened by the analytic comparison between inverse polynomials and 2^(-n^ε), and by the fact that a single inverter serves every exponent ε.

```lean
/-- Every polynomial-time computable function has one polynomial-time inverter that,
for every `ε > 0`, succeeds with probability at least `2^(-n^ε)` on infinitely many
input lengths `n`: no function is even subexponentially one-way. -/
def Result : Prop :=
  ∀ f : List Bool → List Bool,
    (∃ F : List (List Bool) → List Bool, PolyTime F ∧ ∀ x, F [x] = f x) →
    ∃ (A : List (List Bool) → List Bool) (q : Polynomial ℕ), PolyTime A ∧
      ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧
        (2 : ℝ) ^ (-((n : ℝ) ^ ε)) ≤
          prob (n + q.eval n) (fun z =>
            f (A [unary n, f (z.take n), z.drop n]) = f (z.take n))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English matches the Lean statement. It covers every polynomial-time f. A single A and q are chosen before ε. For every ε > 0 and every N, there is some n ≥ N with n ≥ 1 where the success probability is at least 2^(-n^ε). That is the same as "infinitely many n", and the claim says nothing more.
- **From the wild part.** No. The proof never uses NPHardOnAverage. Pessiland is unusual because it combines average-case hardness with the absence of one-way functions. Only the second half is used here, and that half also holds in Algorithmica and Heuristica. So this is not a consequence of the Pessiland combination. What remains is ¬∃ OWF with the definition unfolded: by de Morgan, there is an inverter succeeding with probability at least 1/n^c infinitely often. That is then weakened using the easy fact that 1/n^c ≥ 2^(-n^ε) for large n. The "single inverter for all ε" feature is not extra content either. It comes for free because the negation already gives one fixed A and one c, and one polynomial bound beats 2^(-n^ε) for every ε. The result is a weakening of one conjunct of the hypothesis. It is not a consequence of the wild combination.
- **Novelty.** This is folklore. Polynomial security is a weaker requirement than subexponential security, so a subexponentially secure OWF would already be a one-way function in the ordinary sense. "No OWF ⇒ no subexponentially secure OWF" is therefore immediate. The infinitely-often inversion reading is just the standard negation of the one-way function definition. I did not find a paper stating it as a theorem, but only because it is too trivial to state. The surrounding literature on infinitely-often OWFs and subexponential OWFs treats these relationships as basic.
- **Verdict:** not worth keeping. The result restates half the hypothesis plus an elementary bound comparing polynomials with 2^(-n^ε).

Sources:
- [Impagliazzo's five worlds (blog)](https://blog.computationalcomplexity.org/2004/06/impagliazzos-five-worlds.html)
- [ECCC 2021/055](https://eccc.weizmann.ac.il/report/2021/055/download)
- [ECCC 2023/100](https://eccc.weizmann.ac.il/report/2023/100/download)
- [arXiv 2409.12744](https://arxiv.org/pdf/2409.12744)
- [Bogdanov–Trevisan, Average-Case Complexity](https://arxiv.org/pdf/cs/0606037)
