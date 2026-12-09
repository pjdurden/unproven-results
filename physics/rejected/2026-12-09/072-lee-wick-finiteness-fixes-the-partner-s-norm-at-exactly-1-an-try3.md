# Lee-Wick finiteness fixes the partner's norm at exactly -1 and makes it damp propagation at every Euclidean momentum

- Hypothesis: #72 Effects precede causes at LHC scale ([file](../../hypotheses/072-effects-precede-causes-at-lhc-scale.md), [Lean](../../formal/H072.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [072-lee-wick-finiteness-fixes-the-partner-s-norm-at-exactly-1-an-try3.lean](072-lee-wick-finiteness-fixes-the-partner-s-norm-at-exactly-1-an-try3.lean)

## Result
In every world satisfying the Lee-Wick hypothesis, each species i has a heavier partner pole q (m_i < M_q) with these properties:

1. **Exact ghost norm.** The partner's residue is exactly -1. The hypothesis only says it is negative; finiteness fixes its size.
2. **Spectral sum rule.** The residues of all extra poles of species i add up to exactly the partner's residue. Any other heavy states must therefore carry zero net norm: every further positive-norm resonance needs a matching extra ghost.
3. **Damping at every scale.** For every Euclidean momentum p² ≥ 0, the light-plus-partner propagator satisfies

   0 < D_pair(p²) < 1/(p² + m_i²).

   The ghost lowers the propagator at every Euclidean momentum, not only in the UV, and never flips its sign.

## How it follows from the hypothesis
1. `term_lim`: for any real r and b, p · r/(p + b) → r as p → ∞. This holds because p·r/(p+b) = r - rb/(p+b) once p > -b.
2. `list_lim`: by induction on the list of extra poles, p · Σ r_q/(p + M_q²) → Σ r_q.
3. `pair_res`: combining step 1 for the light pole and the partner gives p · D_pair → 1 + r. The hypothesis says this limit is 0 (`PairUVFinite`). Limits are unique, so r = -1.
4. `uv_sum`: steps 1 and 2 give p · D → 1 + Σ_q r_q for the full propagator. The hypothesis says this limit is 0 (`UVFinite`), so Σ_q r_q = -1. Together with step 3, this sum equals the partner's residue.
5. `pair_bounds`: with r = -1, D_pair = 1/(p²+m²) - 1/(p²+M²). From 0 < m < M we get m² < M². So for p² ≥ 0, 0 < 1/(p²+M²) < 1/(p²+m²), which gives both inequalities.
6. `main` puts these together, using the heavier partner (m < M) supplied by the hypothesis.

## Why the hypothesis is needed
`needs` uses the following world, which satisfies every modelling assumption:
- one species of mass 1;
- the genuine Lee-Wick ghost from `lwPole`: mass 2, residue -1, in the upper half-plane;
- one extra ordinary stable pole: mass 3, residue +1, on the real axis.

Here the full propagator is not UV-finite, because p²·D → 1. The extra residues add up to 0 rather than to the partner's -1, so Result fails, even though the acausal wrong-sign partner is present. The sum rule comes from the hypothesis's finiteness condition, and the exact unit norm comes from the partner's own cancellation. A world with no partner (`plainWorld`) fails Result as well.

```lean
/-- Lee-Wick spectral consequence: every species has a heavier partner of residue exactly `-1`
that carries the entire net norm of the extra spectrum, and the light-plus-partner propagator is
strictly positive yet strictly below the free light propagator at every Euclidean momentum. -/
def Result (w : World) : Prop :=
  ∀ i : Fin w.n, ∃ q ∈ w.extraPoles i,
    w.lightMass i < q.mass ∧ q.residue = -1 ∧
    ((w.extraPoles i).map Pole.residue).sum = q.residue ∧
    ∀ p2 : ℝ, 0 ≤ p2 →
      0 < pairProp (w.lightMass i) q p2 ∧
      pairProp (w.lightMass i) q p2 < 1 / (p2 + w.lightMass i ^ 2)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**1. Match.** The three numbered claims in the English (residue exactly −1, the extra residues summing to the partner's residue, and 0 < D_pair < 1/(p²+m²) for p² ≥ 0) are exactly the three conjuncts of `Result`. There are two small overstatements, neither of which adds mathematical content:
- "Every further positive-norm resonance needs a matching extra ghost" goes slightly too far. `Result` only forces the other residues to have zero net sum. It does not force a one-for-one pairing.
- "Finiteness fixes its size" is a statement about how the result was derived, not about what `Result` says.

The formal statement itself claims no more than the English does, so I count this as a match.

**2. From the wild part: no.** The wild content of the hypothesis is the acausal partner: `0 < q.pos.im` together with `PoleAt (energyPropagator w i) q.pos`, the "effects before causes" part. The derivation never uses either. It uses only these:
- `PairUVFinite`. Since p·(1/(p+m²) + r/(p+M²)) → 1 + r, this condition is just r = −1 stated as a limit.
- `UVFinite`, which gives 1 + Σr_q = 0 in the same way.
- `m < M` and `r < 0`, from which the inequalities in claim 3 follow by elementary algebra.

So `Result` is a near-restatement of the finiteness clauses after one step of asymptotics: the propagator falls faster than 1/p² exactly when the residues sum to zero. That is the old Pauli–Villars regulator condition, and Lee–Wick is the Pauli–Villars field taken as a physical particle. The author's own counterexample (`needs`) proves the point. The acausal ghost is present there and `Result` still fails, so causality violation is not what drives the result. The theorem holds equally well for a ghost on the real axis or in the lower half-plane, i.e. for any ordinary Pauli–Villars regulator.

**3. Novelty: known.** The Lee–Wick / Pauli–Villars propagator 1/(p²−m²) − 1/(p²−M²), with a unit-strength wrong-sign heavy pole, is the textbook setup. The search below did not find a paper stating this exact sum rule, but the condition that the residues sum to zero for 1/p⁴ falloff is the standard Pauli–Villars condition. Sources:
- Lee–Wick Standard Model (residue of the heavy pole has the wrong sign): https://arxiv.org/pdf/0908.3872
- Anselmi, "Purely virtual particles versus Lee-Wick ghosts: physical Pauli-Villars fields" (Lee–Wick treated as a physical Pauli–Villars regulator): https://arxiv.org/pdf/2202.10483
- A related ghost residue sum rule, with complex masses (Z + Z* = 1 + C): https://arxiv.org/pdf/2605.29047
- Original source: https://arxiv.org/abs/0704.1845

**Verdict:** don't keep it. It's a correct but trivial consequence of the modelling choice of what "UV-finite" means, and it doesn't depend on the acausality claim at all.

Sources:
- [The Lee Wick Standard Model](https://arxiv.org/pdf/0908.3872)
- [Purely virtual particles versus Lee-Wick ghosts](https://arxiv.org/pdf/2202.10483)
- [Asymptotic Quantum Dynamics of Ghost Fields](https://arxiv.org/pdf/2605.29047)
- [par.nsf.gov 10165192](https://par.nsf.gov/servlets/purl/10165192)
