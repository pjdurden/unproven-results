# The Lee–Wick partner's residue is exactly -1, so the light-plus-partner propagator becomes a positive Pauli–Villars form

- Hypothesis: #72 Effects precede causes at LHC scale ([file](../../hypotheses/072-effects-precede-causes-at-lhc-scale.md), [Lean](../../formal/H072.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [072-the-lee-wick-partner-s-residue-is-exactly-1-so-the-light-plu-try3.lean](072-the-lee-wick-partner-s-residue-is-exactly-1-so-the-light-plu-try3.lean)

## Result
In a Lee–Wick world, every species has an acausal partner pole (Im E > 0) whose residue is **exactly** -1. The hypothesis only says the residue is negative. For every Euclidean momentum p² ≥ 0, the propagator made of the light pole and this partner is

D_pair(p²) = (M² - m²) / ((p² + m²)(p² + M²)).

It is also strictly positive and strictly smaller than the free propagator 1/(p² + m²). So the negative-norm, acausal state does not make the Euclidean two-point function negative anywhere. It acts exactly like a Pauli–Villars regulator, and the theory itself fixes the regulator's normalization.

## How it follows from the hypothesis
1. `tend_one`: for a > 0, p·1/(p+a) → 1 as p → ∞. This uses 1 - a/(p+a) → 1 and the fact that the two sides agree once p > 0.
2. `residue_of_pair`: if p·(1/(p+a) + r/(p+b)) → 0 with a, b > 0, then r = -1. The left side is p/(p+a) + r·p/(p+b), which tends to 1 + r. Limits are unique, so 1 + r = 0.
3. The hypothesis gives a partner q with PairUVFinite. Applying step 2 with a = m² and b = M² gives q.residue = -1. Only the sign of the residue was assumed.
4. `pair_facts`: with r = -1, 0 < m < M (the mass ordering is part of the hypothesis) and p² ≥ 0, combine the fractions to get the closed form. Since m² < M², we have 1/(p²+M²) < 1/(p²+m²), which gives positivity. Since 1/(p²+M²) > 0, the result is strictly below 1/(p²+m²).
5. `main` puts these together for the partner q, which also has 0 < Im q.pos.

## Why the hypothesis is needed
The Result needs a partner pole in the upper half-plane with residue exactly -1. A world with no partner (`plainWorld`) fails it. Inside the argument, the exact normalization comes only from the finiteness condition. A wrong-sign partner with residue -2, for example, would make D_pair negative at large p². The positivity also needs the mass ordering m < M from the hypothesis. With M < m the pair propagator would be negative everywhere.

```lean
/-- Every species has an acausal partner whose residue is exactly `-1`. The light-plus-partner
propagator then has the Pauli–Villars form and is positive and strictly softer than the free one. -/
def Result (w : World) : Prop :=
  ∀ i : Fin w.n, ∃ q ∈ w.extraPoles i, 0 < q.pos.im ∧ q.residue = -1 ∧
    ∀ p2 : ℝ, 0 ≤ p2 →
      pairProp (w.lightMass i) q p2 =
          (q.mass ^ 2 - w.lightMass i ^ 2) / ((p2 + w.lightMass i ^ 2) * (p2 + q.mass ^ 2)) ∧
      0 < pairProp (w.lightMass i) q p2 ∧
      pairProp (w.lightMass i) q p2 < 1 / (p2 + w.lightMass i ^ 2)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: **MATCH.** The English describes Result correctly: residue exactly −1, the closed form (M²−m²)/((p²+m²)(p²+M²)) for p² ≥ 0, strict positivity, and staying strictly below the free propagator. The line "the theory itself fixes the regulator's normalization" is interpretation, but it is backed by what the proof uses, so it is not an overclaim.

**FROM_WILD.** None of the Lee–Wick-specific content does any work.
- The residue = −1 step comes only from `PairUVFinite`. That is the assumption that p·(1/(p+m²) + r/(p+M²)) → 0, and it forces 1 + r = 0. This is the textbook Pauli–Villars cancellation condition, and the proof is limit algebra.
- The closed form, positivity and the bound below 1/(p²+m²) all follow from combining two fractions, using r = −1 and m < M.
- The parts that make the hypothesis wild never enter the derivation: the upper-half-plane pole (Im pos > 0), the `PoleAt` acausality condition, and the width. `0 < q.pos.im` is just copied over from the hypothesis.
- So Result follows from "finite + heavier partner", which is a modelling assumption, not from microscopic acausality. In fact the same theorem holds for an ordinary Pauli–Villars ghost sitting in the lower half-plane.

**NOVELTY.** The propagator 1/(p²+m²) − 1/(p²+M²), its equivalence to a Pauli–Villars regulator, and its 1/p⁴ falloff are standard. Lee–Wick is commonly described as "promoting Pauli–Villars fields to dynamical degrees of freedom". Grinstein–O'Connell–Wise write this propagator themselves in arXiv:0704.1845. Positivity in the Euclidean region for M > m is immediate from the formula and is not new.

Searches: one web search, "Lee-Wick propagator 1/(p^2-m^2) - 1/(p^2-M^2) Pauli-Villars equivalent".

Sources:
- [arXiv:0704.1845 (Grinstein–O'Connell–Wise)](https://arxiv.org/abs/0704.1845)
- [arXiv:1801.03220, which says Lee–Wick took the Pauli–Villars combination as an indefinite-metric theory](https://arxiv.org/pdf/1801.03220)
- [arXiv:1403.3132](https://www.arxiv.org/pdf/1403.3132)
- [par.nsf.gov/10098230](https://par.nsf.gov/servlets/purl/10098230)
- [arXiv:1812.03603 (Donoghue–Menezes)](https://arxiv.org/pdf/1812.03603)
- [arXiv:2202.10483 (Anselmi, "physical Pauli-Villars fields")](https://arxiv.org/pdf/2202.10483)

Verdict: not worth keeping. Result is a restatement of standard Pauli–Villars algebra, and the Lee–Wick acausality only appears as a copied label.
