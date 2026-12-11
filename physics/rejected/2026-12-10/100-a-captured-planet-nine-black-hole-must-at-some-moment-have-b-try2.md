# A captured Planet Nine black hole must at some moment have been slowed by a force other than the Sun's

- Hypothesis: #100 Planet Nine is a primordial black hole ([file](../../hypotheses/100-planet-nine-is-a-primordial-black-hole.md), [Lean](../../formal/H100.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [100-a-captured-planet-nine-black-hole-must-at-some-moment-have-b-try2.lean](100-a-captured-planet-nine-black-hole-must-at-some-moment-have-b-try2.lean)

## Result
Take any World where the hypothesis holds. Then some unseen body shapes the distant orbits, and at some time t strictly between the Sun's birth and now, the perturbing acceleration on that body points partly against its velocity:

  ⟨v_j(t), P_j(t)⟩ < 0.

Here P_j is everything except the Sun's pull. It is the field of the known planets, stars and Galaxy, plus the direct and indirect pull of the other unseen bodies.

In physical terms, the Sun and the black hole on their own could not have produced the capture. At some moment during the Solar System's life, a third agent was taking orbital energy out of Planet Nine.

## How it follows from the hypothesis
1. Lemma `energy_hasDeriv`. If x' = v and v' = a with x ≠ 0, the specific energy E = |v|²/2 − μ/|x| has time derivative ⟨v, a⟩ + μ|x|⁻³⟨x, v⟩. The proof combines the chain rules for |v|², √(|x|²) and the inverse.
2. Lemma `perturb_power`. The equation of motion in `BodiesObey` gives a = P_j − G(M+m_j)·x/|x|³. Put this into step 1 with μ = G(M + m_j), the reduced mass parameter that `Captured` uses. The Kepler terms cancel and leave dE/dt = ⟨v, P_j⟩.
3. The hypothesis supplies a shaping body j that is `Captured`. So there are times sunBirth ≤ s < tc ≤ now with E(s) > 0 and E(tc) < 0.
4. On [s, tc] the body obeys Newton's law and avoids the Sun (`0 ∈ occupied`), so step 2 holds at every point. In particular E is continuous there.
5. Mean value theorem: some c ∈ (s, tc) has ⟨v(c), P_j(c)⟩ = (E(tc) − E(s))/(tc − s) < 0. Also c lies in (sunBirth, now).

## Why the hypothesis is needed
`needs` is not shown with the empty world. It uses a world `nW` where one body is a primordial black hole of a few Earth masses that really does shape the orbits. In that world the clustering is present, and the counterfactual history without the body is unclustered. However, the body sits still at a fixed bound position for all time, so it was never captured. Its velocity is zero, so the power ⟨v, P⟩ is never negative and Result fails.

`capture_needed` proves all of this. Every part of the hypothesis except `Captured` holds in nW, and Result is false. So the capture clause is what forces the result.

```lean
/-- Acceleration on unseen body `j` apart from the Sun's pull: the known field plus the direct
and indirect pull of the other unseen bodies. -/
def perturb (w : World) (j : Fin w.S.k) (t : ℝ) : E3 :=
  w.S.known t (w.actual.bpos j t) +
    ∑ i ∈ Finset.univ.erase j, (w.S.G * w.S.mass i) •
      (pull (w.actual.bpos i t - w.actual.bpos j t) - pull (w.actual.bpos i t))

/-- Some body shapes the outer orbits, and at some moment after the Sun's birth the non-solar
forces on it did negative work. -/
def Result (w : World) : Prop :=
  ∃ j, Shapes w j ∧ ∃ t ∈ Set.Ioo w.S.sunBirth w.S.now,
    inner ℝ (w.actual.bvel j t) (perturb w j t) < 0
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The Result is: some body j shapes the orbits, and at some time t between the Sun's birth and now, ⟨v_j(t), P_j(t)⟩ < 0. The body of the English claim states this correctly. The headline and the gloss go further:
  - "Slowed by a force other than the Sun's" is wrong. A negative ⟨v, P⟩ means the perturbation lowers the body's two-body Kepler energy E (with μ = G(M+m_j)). It does not mean the speed falls. The rate of change of |v|²/2 is ⟨v,P⟩ − μ⟨v,x⟩/|x|³, and the second term can outweigh the first.
  - "A third agent" is too strong. Setting.known is an arbitrary locally Lipschitz field, not a physical set of bodies. The text calls it "planets, stars and Galaxy", but the formal statement does not say that.
  - The Result never says the body is a black hole, primordial, or of a few Earth masses. The headline's "Planet Nine black hole" holds only by uniqueness inside the hypothesis.
  
  These are real overclaims, so the answer is NO.
- **FROM_WILD.** The Result uses only the `Captured` clause together with the Newtonian equations of motion. The argument is: E goes from positive to negative; in the two-body problem dE/dt = ⟨v,P⟩; so by the mean value theorem, ⟨v,P⟩ < 0 at some moment. This is the textbook fact that two bodies alone cannot capture one another, because Kepler energy is conserved. The black-hole, primordial and mass clauses play no part. The authors' own `capture_needed` shows this: capture is the only clause doing any work. Capture is also not the wild part of the proposal. Every captured-Planet-Nine scenario, including ordinary free-floating planets, makes the same assumption. The result would hold just as well for a rock or a ball of gas.
- **NOVELTY.** Classical. Capture by gravity alone is impossible under energy conservation; it needs a third body, a stellar encounter or dissipation. The Planet Nine capture literature works from this premise: Li & Adams (2016) and Parker et al. (2017) both model capture through encounters in the Sun's birth cluster. Search: "capture of Planet Nine free-floating planet requires third body energy dissipation cluster birth". No source frames it as a new result, because it is standard celestial mechanics.
- **Verdict:** not worth keeping. It is a mean-value-theorem restatement of energy conservation, attached to a hypothesis whose distinctive content (that the body is a primordial black hole) it never uses.

Sources:
- [Parker et al. 2017, "Was Planet 9 captured in the Sun's natal star-forming region?" (arXiv:1709.00418)](https://arxiv.org/pdf/1709.00418)
- [Batygin et al., "The Planet Nine Hypothesis" (arXiv:1902.10103)](https://arxiv.org/pdf/1902.10103)
- [Li & Adams 2016 (arXiv:1602.08496)](https://arxiv.org/pdf/1602.08496)
- [Mustill et al. 2016 (arXiv:1603.07247)](https://arxiv.org/pdf/1603.07247v2)
