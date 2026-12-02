# Lee–Wick finiteness fixes the partner's residue at exactly -1 and the total spectral weight at zero

- Hypothesis: #72 Effects precede causes at LHC scale ([file](../../hypotheses/072-effects-precede-causes-at-lhc-scale.md), [Lean](../../formal/H072.lean))
- Date: 2026-12-02
- Status: REJECTED
- Lean: [072-lee-wick-finiteness-fixes-the-partner-s-residue-at-exactly-1-try1.lean](072-lee-wick-finiteness-fixes-the-partner-s-residue-at-exactly-1-try1.lean)

## Result
Take any species in a Lee–Wick world. Two sum rules hold for its propagator poles:

1. The residues of all its extra poles add up to exactly -1. Including the light pole's +1, the total residue of the propagator is zero.
2. It has an extra pole whose residue is exactly -1. That pole has the same weight as the light state with the opposite sign, so its norm is exactly opposite.

Because the total of the extra residues is also -1, all the remaining extra poles together have zero net residue.

## How it follows from the hypothesis
1. For any constant `c ≥ 0` and residue `r`, `p · r/(p + c) = r - r c/(p + c)` once `p > 0`. Since `r c/(p + c) → 0`, the term `p · r/(p+c)` tends to `r` as `p → ∞` (`term_tendsto`).
2. Induction over the list of extra poles, with the limits added at each step, gives `p · Σ_q r_q/(p + M_q²) → Σ_q r_q` (`list_tendsto`).
3. Adding the light pole (`r = 1`, `c = m²`) gives `p · D(p) → 1 + Σ_q r_q` for the full propagator (`full_tendsto`). Applying step 1 to the light pole and to one partner gives `p · D_pair(p) → 1 + r_q` (`pair_tendsto`).
4. The hypothesis says `p · D(p) → 0` (UV finiteness). Limits in ℝ are unique, so `1 + Σ_q r_q = 0`.
5. The hypothesis also supplies a partner `q` whose pair propagator is UV-finite. Uniqueness of limits gives `1 + r_q = 0`, so `r_q = -1`.

## Why the hypothesis is needed
In an ordinary world with no partner poles (`plainWorld`), the extra residues add up to `0`, not `-1`, and no pole has residue -1. Both sum rules fail there. They come entirely from the Lee–Wick requirement that the partner cancels the light pole in the UV, which turns the qualitative claim "wrong sign" into the exact value -1.

```lean
/-- Sum of the residues of all extra poles of species `i`. -/
def totalExtraResidue (w : World) (i : Fin w.n) : ℝ :=
  ((w.extraPoles i).map Pole.residue).sum

/-- Spectral sum rules: total residue (light pole plus extras) vanishes, and some extra
pole carries residue exactly `-1`, exactly opposite to the light state. -/
def Result (w : World) : Prop :=
  ∀ i : Fin w.n, 1 + totalExtraResidue w i = 0 ∧ ∃ q ∈ w.extraPoles i, q.residue = -1
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**Match.** The English says the same thing as `Result`: 1 + Σ r_q = 0, and some extra pole has r_q = −1. The line about the remaining poles having zero net residue follows directly from those two facts. The phrase "norm exactly opposite" is a reading of the sign, not an extra claim. The title "Lee–Wick finiteness fixes…" is accurate. The proof uses only the finiteness parts of the hypothesis.

**From the wild part: no.** The wild part of the hypothesis is microscopic acausality: the partner pole sits in the upper half-plane (`0 < q.pos.im`, `PoleAt`), so effects come before causes. The proof never uses it. It also never uses `q.mass > m`, `q.width > 0` or `residue < 0`. It uses only `UVFinite` and `PairUVFinite`, and those are defined so that they are equivalent to the result:
- In this model, `p·D(p) → 1 + Σ r_q` always holds, because p·r/(p+c) → r. So "p·D → 0" is the same statement as "1 + Σ r_q = 0".
- In the same way, `PairUVFinite` for one partner is the same statement as r_q = −1.

So `Result` just restates the finiteness definitions in partial-fraction form. It is a one-line fact about rational functions, plus uniqueness of limits. The `plainWorld` contrast doesn't help: it only shows that dropping the definition drops its restatement. The result says nothing about acausality, the hierarchy problem, or anything experiment could test.

**Novelty: known.** The Lee–Wick propagator 1/(p²−m²) − 1/(p²−M²), with the partner's residue at −1 so the UV behaviour cancels, is the defining input of Grinstein–O'Connell–Wise (arXiv:0704.1845). Superconvergence sum rules of the form "total spectral weight = 0", including versions for complex Lee–Wick pole pairs, are standard; examples are listed in the sources below. Search used: "Lee-Wick propagator partner residue -1 sum of residues vanishes superconvergence".

**Verdict:** not worth keeping. It is a tautology that comes from the definitions, and the hypothesis's wild content is never used.

Sources:
- [Grinstein–O'Connell–Wise, arXiv:0704.1845](https://arxiv.org/abs/0704.1845)
- [Complex poles and spectral function of Yang-Mills theory, arXiv:1812.03116](https://arxiv.org/pdf/1812.03116)
- [Donoghue–Menezes, arXiv:1812.03603](https://arxiv.org/abs/1812.03603v2)
- [Asymptotic Quantum Dynamics of Ghost Fields, arXiv:2605.29047](https://arxiv.org/pdf/2605.29047)
- [A new formulation of Lee-Wick QFT, arXiv:1703.04584](https://arxiv.org/pdf/1703.04584)
- [Super-renormalizable or Finite Lee-Wick Quantum Gravity, arXiv:1602.02421](https://arxiv.org/pdf/1602.02421)
