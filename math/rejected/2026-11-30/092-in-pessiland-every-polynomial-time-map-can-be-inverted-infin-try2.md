# In Pessiland, every polynomial-time map can be inverted infinitely often by a deterministic algorithm with a short advice string

- Hypothesis: #92 We live in Pessiland ([file](../../hypotheses/092-we-live-in-pessiland.md), [Lean](../../formal/H092.lean))
- Date: 2026-11-30
- Status: REJECTED
- Lean: [092-in-pessiland-every-polynomial-time-map-can-be-inverted-infin-try2.lean](092-in-pessiland-every-polynomial-time-map-can-be-inverted-infin-try2.lean)

## Result
Suppose `F` is any polynomial-time function. Then there is a polynomial-time algorithm `A`, a polynomial `q` and a constant `c` with this property. For infinitely many lengths `n`, there is one fixed string `r` of length `q(n)` such that the deterministic procedure `y ↦ A(1^n, y, r)` finds an `F`-preimage of `F(x)` for at least a `1/n^c` fraction of all `x` of length `n`.

The hypothesis only gives inverters that use fresh random coins on every input. The result removes that randomness: for each good length, a single coin string, chosen once, works as advice for a `1/n^c` fraction of all inputs at the same time.

## How it follows from the hypothesis
1. **Randomized inverter (`inv_of_polyTime`).** Take a polynomial-time `F`. Then `x ↦ F [x]` is computed by `F` itself, so it is not one-way, because Pessiland has no one-way functions. Pushing the negation through the quantifiers gives a polynomial-time `A`, a polynomial `q` and a constant `c` with this property. For infinitely many `n ≥ 1`, the probability over `z` of length `n + q(n)` that `A [1^n, F[z.take n], z.drop n]` is a preimage is at least `1/n^c`.
2. **Splitting the random string (`splitEquiv`, `take_ofFn_add`, `drop_ofFn_add`, `card_split`).** Uniform `z : Fin (n+k) → Bool` corresponds to a pair of independent uniform blocks: an input `x` of length `n` and coins `r` of length `k`. The equivalence is `(Fin (n+k) → Bool) ≃ (Fin k → Bool) × (Fin n → Bool)`, and it matches `List.take n` and `List.drop n` of `List.ofFn z`. So the number of good `z` equals the sum over all coin strings `b` of the number of good `x` for that `b`.
3. **Averaging (`exists_good_coins`).** Suppose every coin string had a good-input fraction below `ε`. Then each slice count is below `ε·2^n`, so the total is below `2^k·ε·2^n = ε·2^(n+k)`. That contradicts the overall success probability being at least `ε`. So some single coin string `r` of length `k` gives fraction at least `ε`.
4. **Assembling (`main`).** Apply step 3 with `ε = 1/n^c` and `k = q(n)` at each of the infinitely many lengths from step 1.

## Why the hypothesis is needed
The proof uses the no-one-way-function half of Pessiland. The average-case-hardness half is not used. The result cannot be proved outright. In the standard cryptographic setting, one-way functions are believed to exist that are secure even against adversaries with polynomial advice. Such a function would have no advice inverter of this kind, so proving the result unconditionally would rule them out. The step from "not one-way" to a fixed advice string is the averaging argument over the split random string.

```lean
/-- `F` (on one-component inputs) is inverted, for infinitely many lengths `n`, by a fixed
deterministic polynomial-time algorithm using one advice string of length `q n`, on at least
a `1/n^c` fraction of inputs of length `n`. -/
def AdviceInvertible (F : List (List Bool) → List Bool) : Prop :=
  ∃ (A : List (List Bool) → List Bool) (q : Polynomial ℕ) (c : ℕ), PolyTime A ∧
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧ ∃ r : List Bool, r.length = q.eval n ∧
      1 / (n : ℝ) ^ c ≤ prob n (fun x => F [A [unary n, F [x], r]] = F [x])

/-- Every polynomial-time function is invertible infinitely often by a deterministic
polynomial-time algorithm with polynomial-length advice. -/
def Result : Prop :=
  ∀ F : List (List Bool) → List Bool, PolyTime F → AdviceInvertible F
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English text describes Result accurately. It quantifies over every polynomial-time F applied to one-component inputs. It gives a deterministic polynomial-time A, a polynomial q and a constant c. For infinitely many n ≥ 1, one advice string r of length q(n) satisfies Pr_x[F(A(1^n, F(x), r)) = F(x)] ≥ 1/n^c. The words "in Pessiland" only label the conditional setting and add nothing to the claim.
- **FROM_WILD:** Result does not rest on the wild part. The proof only uses the clause "no one-way functions". Unfolding the definition of a strong one-way function gives, for each polynomial-time F, a randomized inverter that succeeds with probability at least 1/n^c on infinitely many lengths. That is a direct restatement of the negated clause. The only step after that is the standard averaging argument that fixes the coins: some coin string r does at least as well as the average. That is the routine "randomized implies non-uniform" fact (Adleman-style), not new mathematics. The half that makes Pessiland Pessiland, "NP is hard on average", is never used. The English text admits this. So Result holds equally in Algorithmica and Heuristica. It is a consequence of the familiar "OWF do not exist" assumption plus routine coin fixing, not of the wild combination. Because the hypothesis is used only in this decorative, unfolded way, the answer is NO.
- **Result itself is not trivial.** It is not provable unconditionally, since one-way functions secure against non-uniform adversaries are believed to exist. Being non-trivial does not make it depend on the wild part.
- **NOVELTY:** This is folklore. "No OWF ⇒ every polynomial-time f is invertible infinitely often by a PPT algorithm" is standard. Impagliazzo–Luby 1989 prove the stronger version where the inverter finds a random inverse, and later papers restate it as a lemma. Turning the randomized inverter into an advice inverter by averaging is textbook. My search did not find a source that states this exact advice formulation, but it is an immediate corollary.
- **Searched:** "one-way functions do not exist implies every polynomial-time function invertible infinitely often non-uniform advice averaging fix random coins".

Sources:
- [Coin Flipping of Any Constant Bias Implies One-Way Functions (arXiv 2105.01400)](https://arxiv.org/pdf/2105.01400)
- [ECCC TR05-015](https://eccc.weizmann.ac.il/report/2005/015/download)
- [ECCC TR09-143](https://eccc.weizmann.ac.il/report/2009/143/download)
- [Inaccessible Entropy I (arXiv 2010.05586)](https://arxiv.org/pdf/2010.05586)
- [Akavia–Goldreich–Goldwasser–Moshkovitz, STOC 2006](https://people.csail.mit.edu/akavia/2006-stocAGGM.pdf)
- [Impagliazzo's Five Worlds (blog)](https://blog.computationalcomplexity.org/2004/06/impagliazzos-five-worlds.html)
