# Spectral dimension two pins the Planck-scale return probability between σ^(-1/2) and σ^(-3/2)

- Hypothesis: #16 Spacetime becomes two-dimensional at short distance ([file](../../hypotheses/016-spacetime-becomes-two-dimensional-at-short-distance.md), [Lean](../../formal/H016.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [016-spectral-dimension-two-pins-the-planck-scale-return-probabil-try1.lean](016-spectral-dimension-two-pins-the-planck-scale-return-probabil-try1.lean)

## Result

Suppose the spectral dimension falls to 2 as σ → 0⁺. Then there is a diffusion scale δ > 0 and constants c, C > 0 such that for every 0 < σ ≤ δ:

  c ≤ σ · P(σ)²  and  σ³ · P(σ)² ≤ C,

which is the same as √c · σ^(-1/2) ≤ P(σ) ≤ √C · σ^(-3/2).

This has two physical consequences:

- **The return probability blows up.** At short scales a diffusing particle becomes certain to return, because P grows at least like σ^(-1/2).
- **It blows up much more slowly than classical spacetime predicts.** σ²P(σ) ≤ √C · σ^(1/2) → 0. So at short distance the return probability is much smaller than any extrapolation of the classical four-dimensional law P ∝ σ^(-2). It even falls below a three-dimensional law.

## How it follows from the hypothesis

1. Since d_S(σ) → 2, the open interval (1, 3) around 2 is eventually reached. This gives an ε > 0 with 1 < d_S(σ) < 3 for all 0 < σ < ε.
2. Since d_S · P = -2σP′ and P > 0:
   - d_S > 1 gives P + 2σP′ < 0 (lemma `key_lo`);
   - d_S < 3 gives 3P + 2σP′ > 0 (lemma `key_hi`).
3. Let G(σ) = σP(σ)². Its derivative is G′ = P(P + 2σP′). By step 2 this is negative on (0, ε), so G is antitone (non-increasing) there (mean value theorem, `antitoneOn_of_deriv_nonpos`).
4. Let H(σ) = σ³P(σ)². Its derivative is H′ = σ²P(3P + 2σP′). By step 2 this is positive on (0, ε), so H is monotone (non-decreasing) there.
5. Take δ = ε/2, c = G(ε/2) > 0 and C = H(ε/2) > 0. For 0 < σ ≤ ε/2, monotonicity gives G(σ) ≥ c and H(σ) ≤ C.

## Why the hypothesis is needed

The world `w2` has P(σ) = σ^(-2), so it is four-dimensional at every scale. It satisfies every `World` assumption, including d_S → 4 in the infrared. But there σ³P(σ)² = 1/σ, which has no bound as σ → 0⁺. So the upper bound fails, and the Result does not follow from the `World` assumptions alone.

The argument needs the short-distance dimension to sit strictly between 1 and 3. A dimension of 4 at the bottom breaks the upper bound, and a dimension of 0 at the bottom would break the lower bound. A limit of exactly 2 is what holds both bounds in place.

```lean
/-- Short-distance scaling window of the return probability: near `σ = 0`
`P σ` lies between a multiple of `σ^(-1/2)` and a multiple of `σ^(-3/2)`,
written without roots as bounds on `σ P²` and `σ³ P²`. -/
def Result (w : World) : Prop :=
  ∃ δ > 0, ∃ c > 0, ∃ C > 0, ∀ σ : ℝ, 0 < σ → σ ≤ δ →
    c ≤ σ * w.P σ ^ 2 ∧ σ ^ 3 * w.P σ ^ 2 ≤ C
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
**Match.** The English goes beyond what `Result` says in four places.
1. "The diffusing particle becomes certain to return." P is a heat-kernel trace, which is a density. It is not a probability bounded by 1, so P → ∞ does not mean "certain to return." `Result` says nothing about certainty.
2. "It even falls below a three-dimensional law." `Result` only gives P ≤ √C·σ^(-3/2). That is bounded by a multiple of the 3D law, not below it.
3. "A limit of exactly 2 is what holds both bounds in place." This is false by the write-up's own argument. Any short-distance limit strictly between 1 and 3 gives the same bounds, so 2 is not singled out.
4. "A dimension of 0 at the bottom would break the lower bound." This is asserted but never proven.

**From the wild part.** The proof uses the hypothesis only as "d_S is eventually in (1,3)," which is much weaker than d_S → 2. What remains is basic calculus. If d log P/d log σ stays between −3/2 and −1/2 near zero, then integrating gives σ^(-1/2) ≲ P ≲ σ^(-3/2). That is a coarse, integrated restatement of the hypothesis, and it does not depend on dimension two or on any quantum-gravity physics. It doesn't use the IR-four assumption either. The `w2` counterexample only shows the hypothesis isn't vacuous. It does not show the Result depends on the specific wild content.

**Novelty.** The standard definition in this literature is already K(x,x;s) ∼ (4πs)^(-d_S/2) at small diffusion time. With d_S = 2 that gives P ∼ s^(-1), which is stronger than the stated window up to sub-power corrections. The "propagator goes like ln σ at short distance" result already makes the 2D behaviour explicit. Search: "spectral dimension 2 short distance return probability scaling heat kernel Carlip". Relevant sources:
- [Carlip 2009, arXiv:0909.3329](https://arxiv.org/pdf/0909.3329) ([ar5iv](https://ar5iv.labs.arxiv.org/html/0909.3329))
- [Carlip 2010, arXiv:1009.1136](https://pdf.arxiv.org/pdf/1009.1136) ([ar5iv](https://ar5iv.arxiv.org/html/1009.1136))
- [arXiv:1605.05694](https://ar5iv.labs.arxiv.org/html/1605.05694)
- [arXiv:0911.0401](https://arxiv.org/pdf/0911.0401)
- [arXiv:hep-th/9801099](https://arxiv.org/pdf/hep-th/9801099)
- [arXiv:1408.0199](https://pdf.arxiv.org/pdf/1408.0199)

**Verdict.** Don't keep it. The Result is a weakened power-law sandwich that follows from any limiting dimension in (1,3), and the English overstates it.
