# The body shaping the outer orbits is older than the Sun and far denser than nuclear matter, and some distant orbit is not circular

- Hypothesis: #100 Planet Nine is a primordial black hole ([file](../../hypotheses/100-planet-nine-is-a-primordial-black-hole.md), [Lean](../../formal/H100.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [100-the-body-shaping-the-outer-orbits-is-older-than-the-sun-and-try1.lean](100-the-body-shaping-the-outer-orbits-is-older-than-the-sun-and-try1.lean)

## Result
In every World where the hypothesis holds, there is an unseen body j with three properties:
1. It formed before the Sun was born.
2. Its mean density, mass j / ((4/3) π radius j³), is at least 3 c⁶ / (12800 π G³ M⊕²).
3. At least one observed distant small body has a nonzero perihelion direction today, so its orbit is not circular.

In SI units the density bound is about 5 × 10²⁷ kg/m³. That is roughly ten orders of magnitude above the density of an atomic nucleus. The proposal only says "black hole of a few Earth masses", but this bound applies to the whole region holding the body's mass. So no planet made of ordinary or nuclear matter can play this role. The bound depends only on c, G and the Earth's mass, not on the body's actual mass.

## How it follows from the hypothesis
1. Take the body j that the hypothesis provides. It shapes the outer orbits and is a primordial black hole of a few Earth masses.
2. Age: IsPrimordial gives formed j < radEnd. The setting gives radEnd < sunBirth. So formed j < sunBirth.
3. Size: IsBlackHole gives r ≤ 2Gm/c². Multiplying out gives r c² ≤ 2Gm. Cubing both sides (they are nonnegative) gives r³ c⁶ ≤ 8 G³ m³.
4. Mass: FewEarthMasses gives 0 < m ≤ 20 M⊕, so m² ≤ 400 M⊕². This gives 8 G³ m³ ≤ 8 G³ m · 400 M⊕².
5. Density: combining steps 3 and 4 gives 4π r³ c⁶ ≤ 12800 π G³ m M⊕². Cross-multiplying turns this into the density bound (lemma `density_bound`).
6. Orbits: Shapes includes Clustered, so the mean resultant length is at least kappa > 0. Suppose every perihelion direction were zero. Then the sum would be zero, the resultant would be zero, and kappa > 0 would be contradicted. So some distant body has a nonzero perihelion direction (lemma `tno_noncircular`).

## Why the hypothesis is needed
The Result claims there is an unseen body. The empty-sky World `eW` has no unseen bodies (k = 0), so the Result fails there (`needs`). The density bound comes only from combining the horizon condition with the upper mass limit. Step 6 comes from the clustering that the body is supposed to produce.

```lean
/-- Mean density of the region holding the mass of unseen body `j`. -/
def bodyDensity (S : Setting) (j : Fin S.k) : ℝ :=
  S.mass j / (4 / 3 * Real.pi * S.radius j ^ 3)

/-- Some unseen body predates the Sun and exceeds a universal density set only by `c`, `G` and the
Earth's mass, and some distant small body currently has a non-circular orbit. -/
def Result (w : World) : Prop :=
  ∃ j : Fin w.S.k, w.S.formed j < w.S.sunBirth ∧
    3 * w.S.c ^ 6 / (12800 * Real.pi * w.S.G ^ 3 * w.S.earthMass ^ 2) ≤ bodyDensity w.S j ∧
    ∃ i : Fin w.S.n,
      apsis (w.S.G * w.S.sunMass) (w.actual.tpos i w.S.now) (w.actual.tvel i w.S.now) ≠ 0
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
**MATCH problems.**
- The English headline says "**the body shaping the outer orbits** is older than the Sun and far denser…". But the Lean `Result` only says ∃ j with `formed j < sunBirth` and the density bound. It never says that j `Shapes` anything, so tying the claim to the shaping body is an overclaim.
- Conjunct 3 is separately quantified: ∃ i where `apsis ≠ 0`. That is a fact about some test particle and is not linked to j.
- "Older than the Sun" is weaker than it sounds. `formed`, `radEnd` and `sunBirth` are free labels in the structure with no dynamics behind them.
- The numbers check out. 3c⁶/(12800πG³M⊕²) ≈ 5×10²⁷ kg/m³, which is about 10 orders of magnitude above nuclear density (~2×10¹⁷).
- The headline mismatch alone is enough for NO.

**FROM_WILD problems.** Every conjunct is a trivial unpacking of definitions or simple algebra:
1. **Age.** `formed < radEnd` (the definition of IsPrimordial) combined with the setting axiom `radEnd < sunBirth`. That is plain transitivity of two stipulated inequalities.
2. **Density.** r ≤ 2Gm/c² and m ≤ 20 M⊕ give ρ ≥ 3c⁶/(32πG³m²) ≥ 3c⁶/(12800πG³M⊕²). This is just the textbook mean density inside a Schwarzschild radius, with the mass upper bound plugged in. It uses only the definitions IsBlackHole and FewEarthMasses, not anything about capture, primordial origin or Planet Nine dynamics. The bound is an artefact of the chosen 20 M⊕ cutoff and the "radius ≤ r_s" encoding.
3. **Non-circular orbit.** Clustered means resultant ≥ κ > 0, so not every apsis vector is zero. That is a triviality of the averaging definition: the hypothesis is used only to say "some vector is nonzero". It says nothing physical about the orbits.
- The `needs` witness (k = 0) only shows that the existential quantifier needs at least one body. It does not show any dependence on the wild content.
- Nothing here rests on "Planet Nine is a PBH" beyond restating the defining inequalities, so it is a decorative use of the hypothesis.

**NOVELTY.** "A ~5 M⊕ black hole has a Schwarzschild radius of ~4–5 cm and is far denser than nuclear matter" is stated in Scholtz & Unwin and in popular coverage. The density follows from r_s ≈ 8.9 mm per Earth mass, which I checked myself.

**Verdict:** discard. It is a dressed-up statement of the Schwarzschild density plus definitional bookkeeping.

Sources:
- [Scholtz & Unwin, arXiv 1909.11090](https://arxiv.org/abs/1909.11090v1)
- [PRL 125, 051103](https://ui.adsabs.harvard.edu/abs/2020PhRvL.125e1103S)
- [PBS Nova](https://www.pbs.org/wgbh/nova/article/planet-nine-primordial-black-hole)
- [Space.com](https://www.space.com/planet-nine-ancient-black-hole-theory.html)
- [APS Physics](https://physics.aps.org/articles/v13/s97)
- [Physics Forums thread](https://physicsforums.com/threads/is-planet-9-actually-a-primordial-black-hole.978320)
