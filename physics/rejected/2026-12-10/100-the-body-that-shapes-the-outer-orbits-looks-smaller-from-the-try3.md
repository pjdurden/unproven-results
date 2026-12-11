# The body that shapes the outer orbits looks smaller from the Sun than 40 G M_Earth / (c² r_Neptune) radians

- Hypothesis: #100 Planet Nine is a primordial black hole ([file](../../hypotheses/100-planet-nine-is-a-primordial-black-hole.md), [Lean](../../formal/H100.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [100-the-body-that-shapes-the-outer-orbits-looks-smaller-from-the-try3.lean](100-the-body-that-shapes-the-outer-orbits-looks-smaller-from-the-try3.lean)

## Result

In any World where the hypothesis holds, take any body that shapes the outer orbits. Its present angular radius as seen from the Sun, R / |x(now)|, is strictly below

  40 G M_Earth / (c² r_N),

where r_N is Neptune's heliocentric distance. In physical units, 40 G M_Earth / c² is about 0.18 m and r_N is about 4.5 × 10¹² m. The bound is therefore about 4 × 10⁻¹⁴ rad, or roughly 10⁻⁸ arcsec. That is many orders of magnitude below what any telescope can resolve. Under this hypothesis, no instrument could ever resolve the perturber's disk.

## How it follows from the hypothesis

1. **Uniqueness.** The hypothesis gives one body j₀ that shapes the orbits, and every shaping body equals j₀. So any shaping body j is j₀, and every clause about j₀ applies to j.
2. **Black hole.** IsBlackHole gives R c² ≤ 2 G m.
3. **Few Earth masses.** The upper mass bound gives m ≤ 20 M_Earth. With step 2 this gives R c² ≤ 40 G M_Earth, so the body's size is capped by an absolute constant that does not depend on its actual mass.
4. **Capture.** Captured gives a time t_c ≤ now after which the body stays beyond Neptune. Evaluating at t = now gives |x(now)| > r_N.
5. **Combining.** Clear the denominators. Then R c² r_N ≤ 2 G m r_N ≤ 40 G M_Earth r_N < 40 G M_Earth |x(now)|. The last step is strict because |x(now)| > r_N and G, M_Earth > 0. This is R / |x(now)| < 40 G M_Earth / (c² r_N).

## Why the hypothesis is needed

Steps 2 and 3 are what bound the size. The black-hole condition alone allows any radius for a heavy enough body, and the mass bound alone allows any radius at all. A shaping body that is an ordinary extended object can look as large as you like.

`needs` shows this with an explicit World. It uses the same dynamics and the same shaping body as the satisfiability witness, but the body's radius is 10. That body still shapes the orbits: they are clustered with it and unclustered without it. Its angular radius from the Sun is 10, which is above the bound of 480/53.

```lean
/-- Angular radius (small-angle) of unseen body `j` as seen from the Sun at time `t`. -/
def angRadius (w : World) (j : Fin w.S.k) (t : ℝ) : ℝ :=
  w.S.radius j / ‖w.actual.bpos j t‖

/-- Every body that shapes the outer orbits subtends, from the Sun at present, an angular
radius below `40 G M_earth / (c^2 r_Neptune)`. -/
def Result (w : World) : Prop :=
  ∀ j, Shapes w j →
    angRadius w j w.S.now < 40 * w.S.G * w.S.earthMass / (w.S.c ^ 2 * w.S.neptune)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**Match.** The core inequality is stated correctly: for every shaping body, R/|x(now)| < 40 G M_⊕ / (c² r_N). The physical numbers also check out: 40 G M_⊕ / c² ≈ 0.18 m, giving about 4×10⁻¹⁴ rad, or about 10⁻⁸ arcsec. But the English also says "no instrument could ever resolve the perturber's disk." Result does not say that. It is a claim about instruments added on top of the formal statement, and it ignores that a black hole's apparent size from lensing or its photon sphere is not R/d. "Looks smaller" also quietly treats R/d as a true angle, when it is a small-angle ratio.

**From wild.** The proof is algebra on three definitions in the hypothesis:
- the Schwarzschild-radius condition, R c² ≤ 2Gm;
- the mass ceiling, m ≤ 20 M_⊕;
- the "stays beyond Neptune" part of `Captured`.

That gives R ≤ 40 G M_⊕ / c² and d > r_N, and dividing gives the result. The wild parts of the hypothesis are not used at all: the primordial origin, the capture history, the dynamics, and the claim that this body is what shapes the orbits. `Shapes` and the uniqueness clause only serve to pick out j. It is a special case of "a black hole of at most 20 Earth masses has a radius under about 18 cm," divided by a distance. The `needs` example only shows that dropping the black-hole clause removes the bound, which is trivial.

**Novelty.** The size is already in the original proposal and the coverage of it. A Planet Nine black hole of about 5 M_⊕ would have a radius of about 5 cm (grapefruit or orange sized), and one of about 10 M_⊕ would be bowling-ball sized. It is described as undetectable by direct imaging, which is why Scholtz and Unwin propose looking for annihilation signals instead. Search used: "Planet Nine primordial black hole Schwarzschild radius 5 cm size cannot be resolved Scholtz Unwin". Sources: [arXiv 1909.11090](https://arxiv.org/abs/1909.11090v1), [ar5iv HTML](https://ar5iv.arxiv.org/html/1909.11090), [NOVA/PBS](https://www.pbs.org/wgbh/nova/article/planet-nine-primordial-black-hole), [APS Physics](https://physics.aps.org/articles/v13/s97), [Durham IPPP](https://www.ippp.dur.ac.uk/news/is-planet-9-a-black-hole/), [Durham repository](https://durham-repository.worktribe.com/output/1295166/what-if-planet-9-is-a-primordial-black-hole), [NBC](https://nbcnews.com/mach/science/our-solar-system-s-mysterious-planet-9-may-actually-be-ncna1061516).

Verdict: not worth keeping. It is the textbook Schwarzschild size of a black hole of a few Earth masses divided by Neptune's distance, and it is already stated in the original proposal.
