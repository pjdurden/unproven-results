# A body older than the Sun, of extreme mean density, on which non-solar forces did negative work after the Sun formed

- Hypothesis: #100 Planet Nine is a primordial black hole ([file](../../hypotheses/100-planet-nine-is-a-primordial-black-hole.md), [Lean](../../formal/H100.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [100-a-body-older-than-the-sun-of-extreme-mean-density-on-which-n-try3.lean](100-a-body-older-than-the-sun-of-extreme-mean-density-on-which-n-try3.lean)

## Result

In every World where the hypothesis holds, some unseen body `j` meets all three of these conditions:

1. **It is older than the Sun.** It formed before the Sun was born: `formed j < sunBirth`.
2. **It is extremely dense.** Its mass `m` and radius `R` satisfy `c^6 R^3 ≤ 3200 G^3 M_earth^2 m`. In other words, `m / R^3 ≥ c^6 / (3200 G^3 M_earth^2)`. In SI units this mean density is above about 10^27 kg/m^3, roughly ten billion times nuclear density.
3. **Non-solar forces did negative work on it.** At some time `t` with `sunBirth ≤ t ≤ now`, the inner product of its velocity with its non-solar heliocentric acceleration is negative. That acceleration is the known field plus the direct and indirect pulls of the other unseen bodies. So at that moment those forces were draining its two-body orbital energy with the Sun, `|v|^2/2 - G(M_sun + m)/|x|`.

## How it follows from the hypothesis

1. **Splitting the acceleration (`acc_split`).** Newton's law for body `j` in `BodiesObey` gives its acceleration as `testAcc (univ.erase j) - G m pull x`. This can be rewritten as `-G(M_sun + m) pull x + perturb`.
2. **Rate of change of the energy (`energy_deriv`).** Take the two-body energy `E = |v|^2/2 - G(M_sun + m)/|x|`. Using `d|v|^2/dt = 2<v, a>`, `|x| = sqrt(|x|^2)` and the derivative of the inverse, the Kepler terms cancel. What remains is `dE/dt = <v, perturb>`. This holds wherever `x ≠ 0`, which is guaranteed because the body is never at the Sun's position (`sun_mem` together with `BodiesObey`).
3. **Older than the Sun.** `IsPrimordial` gives `formed j < radEnd`, and the setting has `radEnd < sunBirth`. Chaining the two gives `formed j < sunBirth`.
4. **Density bound.** `IsBlackHole` gives `R c^2 ≤ 2 G m`. Cubing gives `c^6 R^3 ≤ 8 G^3 m^3`. `FewEarthMasses` gives `m ≤ 20 M_earth`, so `m^2 ≤ 400 M_earth^2`. Together, `8 G^3 m^3 ≤ 3200 G^3 M_earth^2 m`.
5. **A moment of negative work.** `Captured` supplies times `sunBirth ≤ s < tc ≤ now` with `E(s) > 0` and `E(tc) < 0`. Applying the mean value theorem to `E` on `[s, tc]`, with step 2 for the derivative, gives a time `t` in `(s, tc)` where `<v, perturb> = (E(tc) - E(s))/(tc - s) < 0`.

## Why the hypothesis is needed

Without the hypothesis, nothing forces an unseen body to exist at all. The World `eW` has no unseen bodies, so `Result` fails there.

Each condition draws on a different wild clause:
- Formation before the Sun comes only from `IsPrimordial`.
- The density bound needs both `IsBlackHole` and the upper end of `FewEarthMasses`.
- The negative work needs `Captured`.

A Planet Nine that is an ordinary planet satisfies none of these.

```lean
/-- Non-solar heliocentric acceleration felt by unseen body `j`: the known field plus the
direct and indirect pulls of the other unseen bodies. -/
def Setting.perturb (S : Setting) (h : History S.k S.n) (j : Fin S.k) (t : ℝ) : E3 :=
  S.known t (h.bpos j t) +
    ∑ i ∈ Finset.univ.erase j,
      (S.G * S.mass i) • (pull (h.bpos i t - h.bpos j t) - pull (h.bpos i t))

/-- Some unseen body formed before the Sun, has mean density at least
`c^6 / (3200 G^3 M_earth^2)` (in the form `c^6 R^3 ≤ 3200 G^3 M_earth^2 m`), and at some
moment between the birth of the Sun and the present the non-solar forces on it had
negative power. -/
def Result (w : World) : Prop :=
  ∃ j : Fin w.S.k,
    w.S.formed j < w.S.sunBirth ∧
    w.S.c ^ 6 * w.S.radius j ^ 3 ≤ 3200 * w.S.G ^ 3 * w.S.earthMass ^ 2 * w.S.mass j ∧
    ∃ t, w.S.sunBirth ≤ t ∧ t ≤ w.S.now ∧
      inner ℝ (w.actual.bvel j t) (w.S.perturb w.actual j t) < 0
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
**Match.** The English describes the Lean `Result` accurately: formed before the Sun, `c^6 R^3 ≤ 3200 G^3 M_earth^2 m`, and a time in `[sunBirth, now]` where `<v, perturb> < 0`. Three small issues, none serious:
- The Lean docstring calls `m/R^3` a "mean density". That is off by the factor 4π/3. The English states `m/R^3` explicitly, so the formula itself is right.
- The SI figure checks out. `c^6/(3200 G^3 M_earth^2)` ≈ 2×10^28 kg/m^3 for `m/R^3`, which is about 5×10^27 kg/m^3 as a true mean density. That is about 2×10^10 times nuclear density, so "above about 10^27, roughly ten billion times nuclear" holds.
- "Draining its two-body orbital energy" is an interpretation, not part of `Result`. It is backed by the stated `energy_deriv` lemma under `BodiesObey`.

**From the wild part.** No. Each clause of `Result` is a weakened restatement of one clause of `Hypothesis`, reached with elementary steps:
- **Older than the Sun:** `IsPrimordial` gives `formed < radEnd`, and the setting has `radEnd < sunBirth`. That is one transitivity step on a definition.
- **Density bound:** cube `IsBlackHole` (`R c^2 ≤ 2Gm`) and apply `m ≤ 20 M_earth` from `FewEarthMasses`. This is algebra. The physics behind it is textbook: a few-Earth-mass black hole has a Schwarzschild radius of about a centimetre.
- **Negative work:** `Captured` states outright that the energy goes from positive to negative. The mean value theorem then gives a time where `dE/dt < 0`, and `dE/dt = <v, perturb>` follows from Newton's law. That gravitational capture needs energy loss to a third body or external field is standard celestial mechanics: no permanent capture happens in the pure two-body problem. It applies equally to a captured free-floating planet, so it says nothing about black holes.
- **`Shapes` is never used.** That clause is the real Planet Nine content (the clustering of distant orbits, and the counterfactual without the body). The "why the hypothesis is needed" argument rests only on the empty world `eW` with no bodies, which is trivial.

The theorem amounts to "primordial ⇒ old, black hole + low mass ⇒ dense, captured ⇒ energy decreased". Every hypothesis clause is used in an instantiated, decorative way, and nothing new about the PBH proposal comes out of it.

**Novelty.** All three conclusions are immediate or textbook consequences of the definitions and well known in the literature:
- Primordial black holes predate the Sun by definition.
- Scholtz and Unwin (PRL 125, 051103) note that a 5–10 Earth-mass black hole is about the size of a ball, which is the "extreme density".
- Capture requires dissipation or a third-body encounter. Scholtz and Unwin treat PBH capture as equivalent to free-floating-planet capture.

Search used: "Planet Nine primordial black hole capture energy loss three-body density Scholtz Unwin". It found nothing that adds to the formal result.

Sources:
- [arXiv:1909.11090](https://arxiv.org/abs/1909.11090v1)
- [ar5iv version](https://ar5iv.arxiv.org/html/1909.11090)
- [APS Physics synopsis](https://physics.aps.org/articles/v13/s97)
- [PRL DOI](https://doi.org/10.1103/physrevlett.125.051103)
- [ADS record](https://ui.adsabs.harvard.edu/abs/2020PhRvL.125e1103S)
- [Durham repository](https://durham-repository.worktribe.com/output/1295166/what-if-planet-9-is-a-primordial-black-hole)
- [NOVA article](https://www.pbs.org/wgbh/nova/article/planet-nine-primordial-black-hole)

**Verdict:** not worth keeping.
