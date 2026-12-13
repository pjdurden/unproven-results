# Planet Nine would be a trans-Neptunian body denser than 3c⁶/(12800·π·G³·M_⊕²)

- Hypothesis: #100 Planet Nine is a primordial black hole ([file](../../hypotheses/100-planet-nine-is-a-primordial-black-hole.md), [Lean](../../formal/H100.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [100-planet-nine-would-be-a-trans-neptunian-body-denser-than-3c-1-try1.lean](100-planet-nine-would-be-a-trans-neptunian-body-denser-than-3c-1-try1.lean)

## Result
If the hypothesis holds, some unseen body is beyond Neptune today, and its mean density m/((4/3)·π·r³) is at least

  3·c⁶ / (12800·π·G³·M_⊕²).

With real values for G, c and the Earth's mass M_⊕, this is about 5·10²⁷ kg/m³, roughly 10²⁴ times the density of water. The bound depends only on G, c and the Earth's mass. It does not depend on any orbit, on the clustering data or on the Sun's mass.

## How it follows from the hypothesis
1. From the hypothesis, take the body j that shapes the outer orbits. It is a black hole, it has a few Earth masses and it was captured.
2. Captured gives a capture time t_c ≤ now such that the body stays beyond Neptune for every t in [t_c, now]. Taking t = now shows the body is beyond Neptune today.
3. IsBlackHole gives r ≤ 2Gm/c². Since r > 0 and c > 0, this means r·c² ≤ 2Gm, and cubing gives (r·c²)³ ≤ (2Gm)³.
4. FewEarthMasses gives m ≤ 20·M_⊕, so m² ≤ (20·M_⊕)².
5. Clearing the positive denominators, the density inequality becomes 3c⁶·(4/3·π·r³) ≤ m·(12800·π·G³·M_⊕²). The left side equals 4π(rc²)³. By step 3 this is at most 4π(2Gm)³ = 32πG³m·m². By step 4 that is at most 32πG³m·(20M_⊕)², which equals the right side.

## Why the hypothesis is needed
Nothing in a general `World` says there is any unseen body at all, let alone a compact one far from the Sun. In the world `eW` (k = 0, no unseen bodies) there is nothing to be dense or beyond Neptune, so `Result` fails. The bound needs all three parts of the claim together: being a black hole caps the radius in terms of the mass, the few-Earth-mass range caps the mass, and capture puts the body beyond Neptune now.

```lean
/-- Mean density of unseen body `j`, treated as a uniform ball of radius `radius j`. -/
def meanDensity (w : World) (j : Fin w.S.k) : ℝ :=
  w.S.mass j / (4 / 3 * Real.pi * w.S.radius j ^ 3)

/-- Some unseen body lies beyond Neptune today and has mean density at least
`3 c^6 / (12800 π G^3 M_earth^2)`. -/
def Result (w : World) : Prop :=
  ∃ j : Fin w.S.k, w.S.neptune < ‖w.actual.bpos j w.S.now‖ ∧
    3 * w.S.c ^ 6 / (12800 * Real.pi * w.S.G ^ 3 * w.S.earthMass ^ 2) ≤ meanDensity w j
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English says what `Result` says: some unseen body is beyond Neptune now and has mean density m/((4/3)πr³) ≥ 3c⁶/(12800πG³M_⊕²). The numbers check out. With SI values the bound is about 5.1·10²⁷ kg/m³, roughly 5·10²⁴ times water, so "roughly 10²⁴" is fine. The bound really is independent of the orbit and the Sun's mass.
- **Not from the wild part.** The result is just the textbook fact that a black hole's mean density inside its Schwarzschild radius is 3c⁶/(32πG³m²), with the hypothesis's own cap m ≤ 20 M_⊕ plugged in (32·400 = 12800).
  - It uses only `IsBlackHole` (r ≤ 2Gm/c², which is a definition) and the upper half of `FewEarthMasses` (a chosen parameter range).
  - "Beyond Neptune" comes directly from the definition of `Captured` at t = now, which is the ordinary Planet Nine premise, not the PBH part.
  - It never uses the wild parts: `IsPrimordial`, `Shapes`/uniqueness, and the dynamics/clustering structure. Being primordial plays no role.
  - So it is a special case of known GR plus restated modelling assumptions. Any ≤20 M_⊕ black hole, primordial or not and Planet Nine or not, meets the bound.
  - The "Why the hypothesis is needed" argument (k = 0 world) only shows that some body has to exist. That is a trivial reason to need the hypothesis.
- **Novelty.** Scholtz & Unwin (arXiv:1909.11090, PRL 125, 051103) and press coverage already give the Schwarzschild radius of a 5–10 M_⊕ PBH (~4–9 cm, "grapefruit/bowling ball"). The density follows immediately from that. It is also standard textbook material (ρ_BH ∝ c⁶/(G³M²)). I didn't find this exact bound written down, but it is a one-line restatement of known results.
- **Verdict:** not worth keeping.

Sources:
- [Scholtz & Unwin, arXiv:1909.11090](https://arxiv.org/abs/1909.11090v1)
- [PRL 125, 051103 (ADS)](https://ui.adsabs.harvard.edu/abs/2020PhRvL.125e1103S)
- [PBS NOVA](https://www.pbs.org/wgbh/nova/article/planet-nine-primordial-black-hole)
- [Yahoo News](https://news.yahoo.com/planet-9-actually-black-hole-142200521.html)
- [Space.com forum](https://forums.space.com/threads/is-planet-nine-actually-a-grapefruit-d-black-hole-big-new-telescope-could-find-out.32366)
- [Space.com](https://www.space.com/planet-nine-ancient-black-hole-theory.html)
