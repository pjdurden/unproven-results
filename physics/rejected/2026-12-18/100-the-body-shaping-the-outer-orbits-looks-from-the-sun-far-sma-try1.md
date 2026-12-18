# The body shaping the outer orbits looks from the Sun far smaller than 40 G M_Earth / (c² r_Neptune)

- Hypothesis: #100 Planet Nine is a primordial black hole ([file](../../hypotheses/100-planet-nine-is-a-primordial-black-hole.md), [Lean](../../formal/H100.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [100-the-body-shaping-the-outer-orbits-looks-from-the-sun-far-sma-try1.lean](100-the-body-shaping-the-outer-orbits-looks-from-the-sun-far-sma-try1.lean)

## Result
Take any world where the hypothesis holds. Then the body that shapes the outer orbits is at some heliocentric distance d now, and its radius R satisfies

  R / d < 40 G M_Earth / (c² r_Neptune).

So the angle the body subtends as seen from the Sun has a fixed upper bound that depends only on G, c, the Earth's mass and Neptune's distance. With GM_Earth/c² ≈ 4.4 mm, the numerator 40 G M_Earth / c² is about 18 cm. Taking r_Neptune ≈ 4.5 × 10¹² m, the bound is about 4 × 10⁻¹⁴ rad, or roughly 10⁻⁸ arcseconds. This is many orders of magnitude below what any telescope can resolve. Under the hypothesis, then, Planet Nine can never show up as a resolved disc, whatever its actual distance is. In Lean the bound is stated without division: c² · r_N · R < 40 G M_Earth · d.

## How it follows from the hypothesis
1. Unpack the hypothesis. It gives a body j that shapes the outer orbits, is a black hole (R ≤ 2Gm/c²), has a few Earth masses (m ≤ 20 M_Earth), and was captured.
2. From the capture clause, take times s < t_c ≤ now such that the body stays beyond Neptune on [t_c, now]. Evaluating at `now` gives r_N < d.
3. Multiply the black-hole inequality by c² > 0 and clear the division. This gives R c² ≤ 2 G m.
4. Use G > 0 and m ≤ 20 M_Earth to get 2 G m ≤ 40 G M_Earth. So R c² ≤ 40 G M_Earth, which caps the radius at about 18 cm.
5. Multiply step 4 by r_N > 0. Then multiply r_N < d by 40 G M_Earth > 0. Chaining the two gives c² r_N R < 40 G M_Earth d.

## Why the hypothesis is needed
The result says a body exists with these properties. Only the hypothesis supplies such a body, together with a compactness bound, a mass cap and a location beyond Neptune. In the world with no unseen bodies (k = 0), which is allowed by `Setting`, nothing can witness the result, so it fails. Each part of the hypothesis is used. Being a black hole and having a few Earth masses give the size bound, and capture gives the distance bound.

```lean
/-- The body shaping the outer orbits subtends, as seen from the Sun now, an angular radius
`radius / distance` below `40 G M_Earth / (c^2 r_Neptune)` (stated multiplicatively). -/
def Result (w : World) : Prop :=
  ∃ j, Shapes w j ∧
    w.S.c ^ 2 * w.S.neptune * w.S.radius j <
      40 * w.S.G * w.S.earthMass * ‖w.actual.bpos j w.S.now‖
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** Lean's `Result` only says c²·r_N·R < 40·G·M_E·d, a plain strict inequality. The English title says the body looks "far smaller" than the bound, and the text adds that it can "never show up as a resolved disc". The formal statement doesn't say either of those. The numbers are right: 40GM_E/c² ≈ 17.7 cm, and dividing by 4.5×10¹² m gives about 4×10⁻¹⁴ rad. But the observational conclusion depends on those numbers and on how telescopes work, and the Lean statement contains neither. There's also a small mismatch: "whatever its actual distance is" really means "given d > r_N", which comes from the capture clause. Because the English says more than `Result`, the answer is NO.
- **From the wild part.** The result is just the definitions put together. `IsBlackHole` sets R ≤ 2Gm/c² by definition. `FewEarthMasses` gives m ≤ 20 M_E. `Captured`, evaluated at `now`, gives d > r_N. Chaining these three is a few lines of `linarith`-style algebra. The physics content is "the Schwarzschild radius of a body of 20 Earth masses or less is at most about 18 cm", which is textbook GR. `Shapes`, `IsPrimordial`, the dynamics and the clustering are all carried along unused. The existence clause of `Result` is copied straight out of the `Hypothesis` witness. The argument that the hypothesis is necessary only uses the k = 0 world, where no body exists at all, so it shows nothing about the wild claim itself. In short, this is a corollary that holds by definition, and it doesn't follow from Planet Nine actually being a primordial black hole.
- **Novelty.** Scholtz and Unwin, and the press coverage of their paper, already state that a black hole of 5–10 Earth masses has a radius of a few cm ("orange", "baseball to bowling ball"). They also say it can't be resolved or seen in the optical or infrared, which is why they propose looking for annihilation or flare signals instead. The angular-size bound is that same fact divided by a distance. Searches run: "Planet Nine primordial black hole Schwarzschild radius 5 cm size ball Scholtz Unwin". Sources: [arXiv 1909.11090](https://arxiv.org/abs/1909.11090v1), [ar5iv full text](https://ar5iv.arxiv.org/html/1909.11090), [Yahoo/Popular Mechanics, ~5 cm](https://news.yahoo.com/planet-9-actually-black-hole-142200521.html), [NBC, baseball to bowling ball](https://nbcnews.com/mach/science/our-solar-system-s-mysterious-planet-9-may-actually-be-ncna1061516), [APS Physics](https://physics.aps.org/articles/v13/s97), [PBS NOVA](https://www.pbs.org/wgbh/nova/article/planet-nine-primordial-black-hole), [Durham repository](https://durham-repository.worktribe.com/output/1295166/what-if-planet-9-is-a-primordial-black-hole).
- **Verdict:** not worth keeping.
