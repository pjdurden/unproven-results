# A Lee–Wick propagator cannot satisfy any causal growth bound in the upper half-plane

- Hypothesis: #72 Effects precede causes at LHC scale ([file](../../hypotheses/072-effects-precede-causes-at-lhc-scale.md), [Lean](../../formal/H072.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [072-a-lee-wick-propagator-cannot-satisfy-any-causal-growth-bound-try2.lean](072-a-lee-wick-propagator-cannot-satisfy-any-causal-growth-bound-try2.lean)

## Result
Take any species in a Lee–Wick world. Let g be any function that is non-increasing on (0, ∞). Then the energy-plane propagator f does **not** satisfy

  ‖f(z)‖ ≤ g(Im z) for every z with Im z > 0.

Retarded response functions are controlled by estimates of this type: C/Im z, C/(Im z)^k, Hardy-space and Paley–Wiener-type bounds. Each of them may get worse as z approaches the real axis, but must not get worse deeper inside the upper half-plane. The result says the Lee–Wick propagator breaks every bound of this form, whatever the choice of g.

For contrast, `causal_bound` proves the following. If every extra pole of a species lies in the closed lower half-plane, then f satisfies this kind of bound with g(y) = (1 + Σ|r_q|)/y. So `causal_worlds_fail` shows that every causal world fails Result. Result therefore separates the acausal worlds from the causal ones.

## How it follows from the hypothesis
1. The hypothesis gives a partner pole q with Im q.pos > 0, and f really is singular there (`PoleAt f q.pos`).
2. Suppose a bound ‖f(z)‖ ≤ g(Im z) holds on the upper half-plane. Apply `PoleAt` with radius ε = Im q.pos / 2 and threshold B = g(Im q.pos / 2). This gives a point z with ‖z − q.pos‖ < ε and ‖f(z)‖ > B.
3. Since |Im(z − q.pos)| ≤ ‖z − q.pos‖ < Im q.pos / 2, we get Im z > Im q.pos / 2 > 0. So z lies strictly inside the upper half-plane, and its distance from the real axis stays above a fixed amount.
4. g is non-increasing on (0, ∞), so g(Im z) ≤ g(Im q.pos / 2) = B.
5. The bound from step 2 gives ‖f(z)‖ ≤ g(Im z) ≤ B < ‖f(z)‖, a contradiction.

## Why the hypothesis is needed
Only the acausal part of the hypothesis drives the proof: a genuine singularity at a point strictly inside the upper half-plane. Here is why causal worlds can't have this property:
- A pole at p with Im p ≤ 0 satisfies |z − p| ≥ Im z − Im p ≥ Im z, so each term obeys ‖r/(z − p)‖ ≤ |r|/Im z.
- The light pole at the real mass m obeys the same bound.
- Adding these up over the list of poles (`term_bound`, `sum_bound`) gives the bound C/Im z, and C/y is non-increasing on (0, ∞).

So every world with no upper-half-plane poles fails Result (`causal_worlds_fail`). In particular `plainWorld` fails it, which proves `needs`. UV finiteness, the mass ordering and the sign of the residue play no role. The upper-half-plane singularity alone is what rules out every causal-type estimate.

```lean
/-- `f` obeys the growth bound `g` in the upper half energy plane. -/
def CausalBound (f : ℂ → ℂ) (g : ℝ → ℝ) : Prop :=
  ∀ z : ℂ, 0 < z.im → ‖f z‖ ≤ g z.im

/-- No growth bound that only worsens toward the real axis can hold for any species. -/
def Result (w : World) : Prop :=
  ∀ i : Fin w.n, ∀ g : ℝ → ℝ, AntitoneOn g (Set.Ioi 0) →
    ¬ CausalBound (energyPropagator w i) g
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English statement matches what `Result` says: for every species and every g that is non-increasing on (0, ∞), the bound ‖f(z)‖ ≤ g(Im z) fails somewhere on Im z > 0. The extra material ("causal worlds fail Result", "Result separates acausal from causal worlds", g(y) = C/y) depends on lemmas that are not part of the Result shown here (`causal_bound`, `causal_worlds_fail`). It is framed as contrast, so I don't count it against MATCH.
- **From the wild part: no, this is a restatement.** The hypothesis already contains `0 < q.pos.im ∧ PoleAt f q.pos`. That says f is unbounded near a point inside the open upper half-plane, which is the hypothesis's own definition of acausality. `Result` just says f is not bounded by any g that stays finite on a strip [Im q/2, ∞). Requiring g to be non-increasing does nothing except guarantee that g is bounded on that strip. After that, the proof is "unbounded near an interior point, so not bounded by any locally bounded function." It is a few lines of point-set reasoning and uses none of the physics.
  - None of the Lee–Wick content is used: not the wrong-sign residue, not the mass ordering, not UV finiteness, not the "partner cancels the light pole" mechanism. The English write-up admits this.
  - Saying "a singularity in the upper half-plane rules out half-plane growth bounds" is basic complex analysis. It is the trivial direction of Titchmarsh / Paley–Wiener. The physics content was put into the hypothesis by assumption, not derived.
- **Weak model.** The extra assumptions `pos.re = mass` and `|pos.im| = width/2` are decorative. Real Lee–Wick poles come in complex-conjugate pairs in p², so the energy-plane picture of one isolated pole above the axis is a caricature. The acausality question in the literature is about contour prescriptions and CLOP pinching, and a toy energy propagator with a single pole doesn't touch that.
- **Novelty.** It is standard that Lee–Wick complex poles break analyticity in the upper half-plane and so break microcausality. This goes back to Lee–Wick and CLOP, and is discussed in Grinstein–O'Connell–Wise (arXiv:0704.1845) and in Anselmi–Piva. My search turned up the conjugate-pair structure and the analyticity/acausality discussion. It didn't mention Titchmarsh by name, but the Titchmarsh link is textbook.
  - Sources: [arXiv:1703.04584](https://arxiv.org/pdf/1703.04584), [arXiv:0810.1928](https://arxiv.org/pdf/0810.1928), [arXiv:1809.05037](https://arxiv.org/pdf/1809.05037), [arXiv:2503.01841](https://arxiv.org/html/2503.01841v3), [arXiv:1812.03603](https://arxiv.org/abs/1812.03603v2)
- **Verdict.** Not worth keeping. The result is a tautological consequence of how the hypothesis encodes acausality, and it says nothing about Lee–Wick physics.
