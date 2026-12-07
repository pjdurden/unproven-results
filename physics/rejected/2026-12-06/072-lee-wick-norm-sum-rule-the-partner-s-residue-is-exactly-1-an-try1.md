# Lee–Wick norm sum rule: the partner's residue is exactly −1, and all extra residues add up to −1

- Hypothesis: #72 Effects precede causes at LHC scale ([file](../../hypotheses/072-effects-precede-causes-at-lhc-scale.md), [Lean](../../formal/H072.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [072-lee-wick-norm-sum-rule-the-partner-s-residue-is-exactly-1-an-try1.lean](072-lee-wick-norm-sum-rule-the-partner-s-residue-is-exactly-1-an-try1.lean)

## Result
Take any world that satisfies the Lee–Wick hypothesis, and any species `i` in it. Two things follow.

1. **The extra residues cancel the light pole.** The residues of all extra poles of species `i` add up to exactly `−1`.
2. **The partner's residue is exactly −1.** There is a partner pole that is heavier than the light pole and has residue exactly `−1`.

The hypothesis only says the partner has negative norm (`r < 0`). The result says its norm is exactly minus the light state's. It also says that any further poles must have residues that sum to zero.

## How it follows from the hypothesis
1. **One pole term (`tend_one`).** For any residue `r` and any shift `c`, `p · r/(p + c) → r` as `p → ∞`. Proof: write the term as `r / (1 + c/p)` once `p > |c|`, and use `c/p → 0`.
2. **A list of poles (`tend_list`).** By induction on the list of extra poles, `p · Σ_q r_q/(p + M_q²) → Σ_q r_q`.
3. **Sum rule (`sumRule`).** Steps 1 and 2 give `p · D(p²) → 1 + Σ_q r_q`, where the `1` comes from the light pole. The hypothesis says the full propagator is UV-finite, so the same quantity tends to `0`. Limits are unique, so `Σ_q r_q = −1`.
4. **Partner residue (`pairResidue`).** By step 1, the pair propagator gives `p · D_pair → 1 + r_q`. The hypothesis says the partner alone cancels the light pole, so this limit is `0`. Hence `r_q = −1`.
5. **Assembly (`main`).** Take the heavier partner pole that the hypothesis gives for each species, and combine steps 3 and 4.

## Why the hypothesis is needed
In the ordinary world (`plainWorld`) there are no extra poles. The residues sum to `0`, not `−1`, so Result fails there. Result only holds because the hypothesis requires UV softening, which turns into these exact constraints on the residues.

```lean
/-- Norm sum rule: the extra residues of every species add up to `-1`, and every species
has a heavier partner pole whose residue is exactly `-1`. -/
def Result (w : World) : Prop :=
  ∀ i : Fin w.n, ((w.extraPoles i).map Pole.residue).sum = -1 ∧
    ∃ q ∈ w.extraPoles i, q.residue = -1 ∧ w.lightMass i < q.mass
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English claim matches Result: for each species, the extra residues sum to −1, and there is a heavier pole with residue exactly −1. The English also says "the other poles' residues sum to zero." Result doesn't state that, but it follows directly from its two parts, so it adds nothing new.
- **Not from the wild part.** The proof only uses the finiteness assumptions, `UVFinite` and `PairUVFinite`. It never uses the wild parts of the hypothesis: the pole in the upper half-plane (acausality), the `PoleAt` condition, the width being positive, or the partner being heavier. The heavier-mass part of Result is just copied from the hypothesis.
  - The finiteness condition, p·D(p²) → 0, says the leading 1/p² term cancels. Since p·r/(p + M²) → r, that means 1 + Σr = 0. This is the textbook Pauli–Villars condition (the coefficients sum to zero), derived from a simple limit.
  - The "partner residue = −1" part is the same calculation for just the light pole and its partner. The hypothesis already says the partner alone cancels the light pole's UV behaviour, and that is the same as saying 1 + r_q = 0. So that part restates the hypothesis.
  - The Lee–Wick features that make it wild (acausality, effects before causes, solving the hierarchy problem) play no role. The world without a partner fails only because it has no extra poles, not because of anything physical.
- **Known.** The Lee–Wick propagator 1/(p²+m²) − 1/(p²+M²) has a partner residue of exactly −1 by construction. Lee and Wick's idea was to treat Pauli–Villars regulator fields as physical particles, and Pauli–Villars regularization requires the coefficients to sum to zero. Both are standard results (Grinstein–O'Connell–Wise 0704.1845; Pauli–Villars 1949).
- **Search.** Query: "Lee-Wick propagator partner residue -1 Pauli-Villars sum of residues condition". The results confirm the Pauli–Villars link and the wrong-sign partner residue:
  - [arXiv 2406.16699](https://arxiv.org/pdf/2406.16699)
  - [arXiv 1210.8061](https://arxiv.org/pdf/1210.8061)
  - [arXiv 2202.10483](https://arxiv.org/pdf/2202.10483)
  - [arXiv 1801.00915](https://arxiv.org/pdf/1801.00915)
  - [arXiv 1812.03603](https://arxiv.org/pdf/1812.03603)
  - [par.nsf.gov/10098230](https://par.nsf.gov/servlets/purl/10098230)
- **Verdict.** Not worth keeping. Result is the Pauli–Villars sum rule, which follows from the modelling assumptions plus finiteness, and it doesn't use the acausal Lee–Wick part of the hypothesis.
