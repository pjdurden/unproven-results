# The 5-flow conjecture implies a mod-5 balanced orientation with edge weights 1 and 2

- Hypothesis: #62 Tutte 5-flow conjecture ([file](../../hypotheses/062-tutte-5-flow-conjecture.md), [Lean](../../formal/H062.lean))
- Date: 2026-12-02
- Status: REJECTED
- Lean: [062-the-5-flow-conjecture-implies-a-mod-5-balanced-orientation-w-try1.lean](062-the-5-flow-conjecture-implies-a-mod-5-balanced-orientation-w-try1.lean)

## Result
Assume Tutte's 5-flow conjecture. Then every finite bridgeless simple graph has an orientation and a weighting of its edges by 1 and 2 such that, at every vertex, the total weight leaving minus the total weight entering is divisible by 5.

In Lean this is an antisymmetric integer function `g`. It is zero off the edges, takes only the values ±1 and ±2 on edges, and its net outflow at every vertex is a multiple of 5. Equivalently, it is a nowhere-zero Z5-flow that uses only the residues ±1 and ±2, written as small integers.

## How it follows from the hypothesis
1. Define `rep5 x` as `x - 5` if `x > 2`, as `x + 5` if `x < -2`, and as `x` otherwise. This gives a small representative of `x mod 5`.
2. Lemma `rep5_dvd`: 5 divides `rep5 x - x` for every integer `x`.
3. Lemma `rep5_neg`: `rep5 (-x) = -(rep5 x)`, so applying `rep5` keeps antisymmetry.
4. Lemma `rep5_zero`: `rep5 0 = 0`.
5. Lemma `rep5_vals`: if `x ≠ 0` and `-5 < x < 5`, then `rep5 x` is one of 1, -1, 2 or -2.
6. Take a bridgeless `G`. The hypothesis gives a nowhere-zero 5-flow `f`. Set `g v w = rep5 (f v w)`.
   - Step 4 makes `g` zero off the edges.
   - Step 3 makes `g` antisymmetric.
   - Step 5 gives the values ±1 and ±2, because `0 < |f| < 5` on every edge.
7. For conservation, sum `rep5 (f v w) - f v w` over all `w`. Each term is divisible by 5 by step 2, so the sum is too. That sum equals `∑ g v w - ∑ f v w`, and `∑ f v w = 0`, so 5 divides `∑ g v w`.

## Why the hypothesis is needed
The Result says that every bridgeless graph has a nowhere-zero flow modulo 5. By Tutte's correspondence between group flows and integer flows, this is equivalent to the 5-flow conjecture, which is open. Without the hypothesis, the strongest general results are Seymour's 6-flow theorem and its Z6 version. Neither one gives any control modulo 5. Even allowing weights 1 and 2, no general method is known that balances every vertex modulo 5 in an arbitrary bridgeless graph. The hypothesis supplies exactly this through the reduction above. The converse (Result implies Hypothesis) would need Tutte's theorem that turns group flows into integer flows, and that theorem is not proved here.

```lean
/-- Every finite bridgeless graph has an orientation with edge weights 1 or 2
whose net weighted outflow at every vertex is divisible by 5. -/
def Result : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), IsBridgeless G →
    ∃ g : V → V → ℤ,
      (∀ v w, ¬ G.Adj v w → g v w = 0) ∧
      (∀ v w, g v w = - g w v) ∧
      (∀ v w, G.Adj v w → g v w = 1 ∨ g v w = -1 ∨ g v w = 2 ∨ g v w = -2) ∧
      (∀ v, (5 : ℤ) ∣ ∑ w, g v w)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** In Result, `g` is antisymmetric, zero off the edges, takes values in {±1, ±2} on edges, and has net outflow at each vertex divisible by 5. Since `g` is antisymmetric, choosing the direction in which `g` is positive gives an orientation with weights 1 and 2. So the English statement says what Result says, no more and no less. The English also notes that this is a nowhere-zero Z₅-flow, which is correct, because ±1 and ±2 are exactly the nonzero residues mod 5.
- **From wild.** Result is just a restatement of the hypothesis. The derivation reduces an integer 5-flow mod 5 and picks representatives in {−2,…,2}, which is a trivial step. The write-up itself admits that Result is equivalent to the 5-flow conjecture by Tutte's theorem: a graph has a nowhere-zero k-flow if and only if it has a nowhere-zero Z_k-flow. So the "consequence" is the conjecture itself in the Z₅ form, which is standard and appears in every textbook treatment. It does depend on the hypothesis, but only because it is the hypothesis. Nothing beyond it is gained. This falls under "restatement or special case", so the answer is NO.
- **Novelty.** The fact that integer k-flows and Z_k-flows are equivalent is Tutte's classical theorem, and the reduction from integer flows to Z_k-flows is its easy direction. Search: "nowhere-zero Z_k flow equivalent nowhere-zero k-flow Tutte 5-flow conjecture Z5". The Wikipedia article and the MIT lecture notes both state the equivalence directly.
- **Verdict.** Not worth keeping. It is a tautological restatement of the hypothesis.

Sources:
- [Nowhere-zero flow – Wikipedia](https://en.wikipedia.org/wiki/Nowhere-zero_flow)
- [MIT 18.438 lecture notes (Goemans)](https://math.mit.edu/~goemans/18438S12/lec5.pdf)
- [Flow modules and nowhere-zero flows (arXiv 2105.03634)](https://arxiv.org/pdf/2105.03634)
