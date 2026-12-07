# The body shaping the outer orbits looks smaller from the Sun than 40 G M_E / (c² R_Neptune)

- Hypothesis: #100 Planet Nine is a primordial black hole ([file](../../hypotheses/100-planet-nine-is-a-primordial-black-hole.md), [Lean](../../formal/H100.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [100-the-body-shaping-the-outer-orbits-looks-smaller-from-the-sun-try3.lean](100-the-body-shaping-the-outer-orbits-looks-smaller-from-the-sun-try3.lean)

## Result
Take any body that shapes the outer orbits. Today, seen from the Sun, its angular radius satisfies

radius / (heliocentric distance) < 40 G M_E / (c² R_Neptune).

Here R_Neptune is Neptune's heliocentric distance. With real values, G M_E / c² ≈ 4.4 mm and R_Neptune ≈ 4.5 × 10¹² m. So the angular radius is below about 4 × 10⁻¹⁴ rad, which is a few nanoarcseconds. Any body that matters dynamically for the outer Solar System is therefore far too small to resolve, whatever telescope is used. This is a geometric reason why imaging searches cannot resolve it. It is separate from how bright the body is.

## How it follows from the hypothesis
1. Uniqueness. The hypothesis gives one body j that shapes the outer orbits and says every shaping body equals j. So the claim only has to be checked for j.
2. Capture. `Captured` gives a capture time tc ≤ now such that the body stays beyond Neptune on [tc, now]. Taking t = now gives R_Neptune < d, where d = ‖x_j(now)‖.
3. Black hole. The body lies inside its Schwarzschild radius: r ≤ 2Gm/c², so r c² ≤ 2Gm.
4. Few Earth masses. m ≤ 20 M_E, so 2Gm ≤ 40 G M_E.
5. Putting these together: r c² R_Neptune ≤ 40 G M_E R_Neptune < 40 G M_E d. Cross-multiplying gives r/d < 40 G M_E / (c² R_Neptune).

## Why the hypothesis is needed
The proof uses the parts of the hypothesis that make it wild: the black-hole condition and the mass range. It also uses the capture condition (the body is now beyond Neptune) and uniqueness. Without the black-hole condition, nothing limits the radius of the shaping body.

The `needs` world is the satisfying witness with only one change: the body's radius is set to 100. All dynamics, the clustering and the counterfactual stay the same, so the body still shapes the outer orbits. Its angular radius is now 100, while the bound is 480/53. So the inequality fails for a genuine shaping body. It does not fail just because no shaping body exists.

```lean
/-- Every body shaping the outer orbits presently subtends, as seen from the Sun, an angular
radius below `40 G M_E / (c^2 R_Neptune)`. -/
def Result (w : World) : Prop :=
  ∀ j, Shapes w j →
    w.S.radius j / ‖w.actual.bpos j w.S.now‖ <
      40 * w.S.G * w.S.earthMass / (w.S.c ^ 2 * w.S.neptune)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** `Result` says that for every j with `Shapes w j`, radius_j / ‖x_j(now)‖ < 40·G·M_E/(c²·R_Nep). The English says the same thing. Two small caveats:
  - Calling the ratio an "angular radius" is the small-angle reading of r/d.
  - "Whatever telescope is used" and "a geometric reason imaging searches cannot resolve it" are commentary added on top. They don't change the formal claim.
  - The numbers check out: 40 × 4.4 mm / 4.5×10¹² m ≈ 3.9×10⁻¹⁴ rad, about 8 nanoarcseconds.
- **From wild.** It doesn't really rest on the wild part. The result just chains three bounds the hypothesis states outright:
  - From `IsBlackHole`: r ≤ 2Gm/c².
  - From `FewEarthMasses`: m ≤ 20 M_E.
  - From `Captured` at t = now: d > R_Nep.

  Multiplying these is one line of algebra. The wild content is used only by plugging in its definitions: "a black hole of ≤20 Earth masses is no wider than 2G·20M_E/c² ≈ 18 cm, and it sits beyond Neptune." That is already the "size of a ball" line in the hypothesis's own "Why wild" text, rewritten as an angle. None of the dynamics carries weight (clustering, the counterfactual history, the Newtonian equations of motion, the primordial condition). The `needs` world only shows that the radius bound is a premise. It doesn't show the result says anything beyond that premise. This is a special case or restatement, not a consequence.
- **Novelty.** Scholtz & Unwin (PRL 125, 051103) already describe the object as a grapefruit-sized, roughly 5 cm black hole with no optical or IR signal. That is why they propose indirect gamma-ray or X-ray searches instead. Turning that size into an angle at more than 30 AU is trivial, though no source I found writes out the angular bound itself. Search used: "Planet Nine primordial black hole Schwarzschild radius 5 cm grapefruit cannot be imaged".
- **Verdict.** Not worth keeping. It is a definitional corollary with no physical or mathematical content beyond r_s = 2Gm/c².

Sources:
- [arXiv 1909.11090 (Scholtz & Unwin)](https://arxiv.org/abs/1909.11090v1)
- [ar5iv version](https://ar5iv.arxiv.org/html/1909.11090)
- [PRL DOI](https://doi.org/10.1103/physrevlett.125.051103)
- [NOVA/PBS: Planet Nine probably isn't a black hole](https://www.pbs.org/wgbh/nova/article/planet-nine-primordial-black-hole)
- [Discover: Planet Nine might be a black hole the size of a baseball](https://www.discovermagazine.com/planet-nine-might-be-a-black-hole-the-size-of-a-baseball-40160)
- [APS Physics synopsis](https://physics.aps.org/articles/v13/s97)
