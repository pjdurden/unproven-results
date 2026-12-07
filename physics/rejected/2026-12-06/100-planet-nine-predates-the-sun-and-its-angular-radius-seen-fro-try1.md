# Planet Nine predates the Sun and its angular radius seen from the Sun is below 40 G M_E / (c² r_Neptune)

- Hypothesis: #100 Planet Nine is a primordial black hole ([file](../../hypotheses/100-planet-nine-is-a-primordial-black-hole.md), [Lean](../../formal/H100.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [100-planet-nine-predates-the-sun-and-its-angular-radius-seen-fro-try1.lean](100-planet-nine-predates-the-sun-and-its-angular-radius-seen-fro-try1.lean)

## Result
Suppose the hypothesis holds. Then some unseen body in the Solar System formed before the Sun was born. From some moment up to the present, its angular radius seen from the Sun has stayed strictly below

  40 G M_E / (c² r_N),

where M_E is the Earth's mass and r_N is Neptune's heliocentric distance. Here angular radius means the body's radius divided by its heliocentric distance. With real values the bound is about 0.18 m / 4.5×10¹² m ≈ 4×10⁻¹⁴ rad, which is roughly 10 nano-arcseconds.

So the body that shapes the outer Solar System is older than the Sun. Seen from the Sun, it is also smaller in angle than any telescope could resolve, even though it outweighs the Earth.

## How it follows from the hypothesis
1. The hypothesis gives one body j with several properties. It is primordial: it formed before the end of the radiation era. That era ended before the Sun's birth, so `formed j < sunBirth`.
2. The capture condition gives a time `tc ≤ now`. At every time t in `[tc, now]`, the body is bound to the Sun and lies outside Neptune's distance, so its heliocentric distance d(t) satisfies `r_N < d(t)`.
3. The black-hole condition gives `radius · c² ≤ 2 G m`.
4. The few-Earth-masses condition gives `m ≤ 20 M_E`, so `2 G m ≤ 40 G M_E`.
5. Clearing the positive denominators turns the bound into `radius · c² · r_N < 40 G M_E · d(t)`. This follows from the chain `radius·c²·r_N ≤ 2Gm·r_N ≤ 40 G M_E·r_N < 40 G M_E·d(t)`. The last step is strict because d(t) > r_N.

## Why the hypothesis is needed
In a Solar System with no unseen bodies there is no such body at all, so the Result fails. The empty world `eW` from the frozen file is that example.

Each part of the hypothesis does work in the bound. Without the black-hole condition, the radius has no upper limit. Without the mass range, `2Gm/c²` has no upper limit. Without capture, nothing keeps the body outside Neptune, so its distance could be small. Without primordial formation, the age claim fails.

```lean
/-- Some unseen body formed before the Sun. From some moment up to the present, its
angular radius seen from the Sun (radius over heliocentric distance) has stayed below
`40 G M_E / (c² r_Neptune)`. -/
def Result (w : World) : Prop :=
  ∃ j : Fin w.S.k, w.S.formed j < w.S.sunBirth ∧
    ∃ tc, tc ≤ w.S.now ∧ ∀ t ∈ Set.Icc tc w.S.now,
      w.S.radius j / ‖w.actual.bpos j t‖ <
        40 * w.S.G * w.S.earthMass / (w.S.c ^ 2 * w.S.neptune)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match fails.** `Result` only says *some* unseen body `j` formed before `sunBirth` and has a small angular radius. It does not say this body is the one that `Shapes` the outer orbits, or that it is unique. The English goes further: its title says "Planet Nine predates the Sun", and it ends with "the body that shapes the outer Solar System is older than the Sun". The proof happens to use the shaping body as its witness, but the statement itself never mentions shaping. The phrase "even though it outweighs the Earth" is also not in `Result`, since `m ≥ M_E/2` allows less than one Earth mass. The numbers are fine: 40GM_E/c² ≈ 0.177 m, and dividing by about 4.5×10¹² m gives about 3.9×10⁻¹⁴ rad, which is about 8 nano-arcseconds.
- **The result doesn't depend on the wild part.** It is a definitional chain of inequalities:
  - The age claim is `formed < radEnd < sunBirth`. The second inequality is the modelling axiom `rad_lt`. So "primordial ⇒ older than the Sun" is true by construction.
  - The angular bound combines three pieces: radius ≤ 2Gm/c² (the definition of a black hole), m ≤ 20 M_E (the definition of the mass range), and d > r_N (one clause of `Captured`).
  - This is just "a black hole of at most 20 Earth masses has a radius under about 18 cm", divided by a distance beyond Neptune. It restates the hypothesis's own size claim ("the size of a ball"). Shaping, clustering, uniqueness and the bound-orbit dynamics play no part.
  - The hypothesis is therefore only used in an instantiated, decorative way. Because the result is weaker than the hypothesis, the `eW` counterexample shows only that the hypothesis is needed, not that the result says anything new.
- **Novelty: known.** Scholtz & Unwin (PRL 125, 051103) and the press coverage state that a 5 M_E primordial black hole would have a radius of about 5 cm (about 4.4 cm from 2GM/c²) and would be unresolvable. A tiny angle at roughly 500 AU follows immediately. Search used: "Scholtz Unwin Planet Nine primordial black hole Schwarzschild radius 5 cm size".
  - https://arxiv.org/abs/1909.11090v1
  - https://ar5iv.arxiv.org/html/1909.11090
  - https://www.technologyreview.com/2019/09/30/410/is-planet-9-actually-a-primordial-black-hole/amp/
  - https://www.pbs.org/wgbh/nova/article/planet-nine-primordial-black-hole
  - https://physics.aps.org/articles/v13/s97
- **Verdict:** don't keep it. It is a trivial restatement of the hypothesis's definitions, and the English overclaims what `Result` says.
