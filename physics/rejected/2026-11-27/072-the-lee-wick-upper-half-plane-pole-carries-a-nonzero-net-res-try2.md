# The Lee–Wick upper-half-plane pole carries a nonzero net residue

- Hypothesis: #72 Effects precede causes at LHC scale ([file](../../hypotheses/072-effects-precede-causes-at-lhc-scale.md), [Lean](../../formal/H072.lean))
- Date: 2026-11-27
- Status: REJECTED
- Lean: [072-the-lee-wick-upper-half-plane-pole-carries-a-nonzero-net-res-try2.lean](072-the-lee-wick-upper-half-plane-pole-carries-a-nonzero-net-res-try2.lean)

## Result

For every species there is a complex energy `z` with three properties:
- `Im z > 0`, so `z` lies in the acausal half-plane.
- `Re z` is larger than the species' light mass.
- The net residue at `z` is nonzero. The net residue is the sum of the residues of all extra poles that sit exactly at `z`.

So the acausal mode cannot be cancelled away. However the extra poles are arranged, the residues stacked at the upper-half-plane point do not add up to zero. In time-domain language, the term `e^{-izt}` for `t < 0` appears with a nonzero coefficient, so the "effects before causes" piece of the response has a real amplitude.

## How it follows from the hypothesis

1. (`net_bound`, induction on the pole list.) Take any list of poles and any point `z₀`. Near `z₀`, the sum `Σ r_q/(z − pos_q)` differs from `(net residue at z₀)/(z − z₀)` by a bounded amount.
   - A pole located at `z₀` adds its residue to the `1/(z − z₀)` coefficient and leaves the difference unchanged.
   - A pole located elsewhere sits at distance `d > 0`. Within radius `d/2` it contributes at most `2|r|/d`, by the triangle inequality.
2. (`main`.) Take the partner `q` given by the hypothesis and set `z = q.pos`. Then `0 < Im z` holds, and `Re z = q.mass > m` follows from the `World` axiom `pole_re`.
3. Suppose the net residue at `q.pos` were zero. Step 1 then bounds the extra-pole sum near `q.pos` by a constant `C`.
4. The light pole sits on the real axis. Within radius `Im q.pos / 2` of `q.pos`, every `z` has `Im z > Im q.pos / 2`, so `‖1/(z − m)‖ ≤ 2/Im q.pos`.
5. Together, `‖energyPropagator(z)‖ ≤ 2/Im q.pos + C` on a whole neighbourhood of `q.pos`. This contradicts `PoleAt`, the clause saying the propagator really is singular at the upper-half-plane point.

## Why the hypothesis is needed

In `plainWorld` there are no extra poles, so every net residue is zero and the Result fails (`needs`).

The proof uses the acausality clause `PoleAt` in an essential way. The UV clauses alone do not give the Result. For example, take a light pole of mass 1 and three extra poles:
- residue −1 at `2 + i/2`;
- residue +1 at `2 + i/2`;
- residue −1 at the real point 3.

This world meets the wrong sign, the mass ordering, the positive width, `Im pos > 0`, `PairUVFinite` and `UVFinite`. Yet the net residue at every upper-half-plane point is zero. What separates this world from the Result is the requirement that the singularity at `2 + i/2` is genuinely there.

```lean
open Classical in
/-- Net residue at the complex energy `z`: the sum of the residues of all poles located at `z`. -/
def netResidue (L : List Pole) (z : ℂ) : ℝ :=
  (L.map (fun q => if q.pos = z then q.residue else 0)).sum

/-- Every species has an upper-half-plane (acausal) energy, heavier than its light pole,
carrying a nonzero net residue. -/
def Result (w : World) : Prop :=
  ∀ i : Fin w.n, ∃ z : ℂ, 0 < z.im ∧ w.lightMass i < z.re ∧
    netResidue (w.extraPoles i) z ≠ 0
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The bulleted claim matches `Result` exactly: there is a z with Im z > 0, Re z greater than the light mass, and a nonzero net residue over the extra poles at z. Two lines go beyond `Result` but only interpret it: "the acausal mode cannot be cancelled away" and "e^{-izt} for t<0 appears with a nonzero coefficient." The Lean model has no time domain, so the second line is not formalized. It is commentary, not part of the stated result, so I let it pass.
- **FROM_WILD:** `Result` adds nothing to the hypothesis.
  - The hypothesis already puts the partner pole at a point with `0 < q.pos.im` and `q.mass > m`. Since `pos.re = mass` is a modelling axiom, the conditions on Im z and Re z are just copied over.
  - The only real content is "net residue ≠ 0." That follows from the `PoleAt` clause by textbook complex analysis: a finite sum of simple poles Σ r/(z−a) is unbounded near z₀ exactly when the residues at z₀ add to a nonzero number. The light pole sits on the real axis, so it can't contribute there.
  - So the result restates "there is a genuine singularity at the upper-half-plane point" in residue language. The physics claims of the hypothesis (wrong sign, being heavier than the light pole, UV finiteness) play no part. The counterexample in the writeup confirms this: the residue clause comes only from `PoleAt`, which the hypothesis states directly.
  - Lean had to do some work for this, but it is a standard fact about meromorphic functions, not something that rests on Lee–Wick physics.
- **NOVELTY:** The Lee–Wick literature treats it as standard that the partner contributes complex-conjugate poles with nonzero (wrong-sign) residue, and that these cause the acausality. Grinstein–O'Connell–Wise (https://arxiv.org/abs/0704.1845) and the papers below cover it; some argue about how many poles there are, but none dispute a nonzero residue. Search: "Lee-Wick complex conjugate poles residue acausality upper half plane propagator."
  - [Donoghue–Menezes, Massive poles in Lee-Wick QFT (1812.03603)](https://arxiv.org/abs/1812.03603v2)
  - [Phenomenological Aspects of Lee-Wick QED (2406.16699)](https://arxiv.org/pdf/2406.16699)
  - [Causality, unitarity and stability in quantum gravity (2206.04072)](https://arxiv.org/pdf/2206.04072)
  - [Ghost propagators with complex-conjugate pole pairs (2501.04097)](https://arxiv.org/html/2501.04097v1)
  - [Unitarity, Lorentz invariance and causality in Lee-Wick theories (0810.1928)](https://arxiv.org/pdf/0810.1928)
  - [Piva et al. (1703.04584)](https://arxiv.org/pdf/1703.04584v2)
- **Verdict:** Not worth keeping. It is a trivial restatement of the hypothesis's own `PoleAt` clause plus known mathematics.
