# A black hole Planet Nine catches at most (20 G M_E / (c² d_Neptune))² of the Sun's light

- Hypothesis: #100 Planet Nine is a primordial black hole ([file](../../hypotheses/100-planet-nine-is-a-primordial-black-hole.md), [Lean](../../formal/H100.lean))
- Date: 2026-11-29
- Status: REJECTED
- Lean: [100-a-black-hole-planet-nine-catches-at-most-20-g-m-e-c-d-neptun-try3.lean](100-a-black-hole-planet-nine-catches-at-most-20-g-m-e-c-d-neptun-try3.lean)

## Result
In any world where the hypothesis holds:
1. Some unseen body shapes the outer orbits.
2. Every such body, at the present time, intercepts a fraction of the Sun's output that is at most (20 G M_E / (c² d_N))². Here d_N is Neptune's heliocentric distance. The intercepted fraction is that of a disk whose radius is the body's radius, seen at its current heliocentric distance d. That fraction is πR²/(4πd²) = (R/(2d))².

With real numbers, G M_E/c² ≈ 4.4 mm and d_N ≈ 4.5·10¹² m, so the bound is about 4·10⁻²⁸. For comparison, an ice giant of a few Earth masses at 500 AU intercepts about 10⁻¹⁵. So the hypothesis forces the body that shapes the outer orbits to be at least about 13 orders of magnitude dimmer in reflected sunlight than a planet with the same mass, wherever it sits on its orbit. The bound holds for every captured orbit beyond Neptune, so it does not depend on a fitted distance. This gives a direct reason why optical surveys can find nothing even if the body exists.

## How it follows from the hypothesis
1. Take the body j that the hypothesis provides. It shapes the outer orbits, so the first part of the Result holds. By the uniqueness clause, every body that shapes the orbits is j.
2. Capture: there is a time tc ≤ now such that j stays beyond Neptune on all of [tc, now]. Applying this at t = now gives d_N < d, where d = ‖bpos j now‖.
3. Few Earth masses: m ≤ 20 M_E. With G > 0 and c² > 0, this gives 2Gm/c² ≤ 2·(20 G M_E/c²).
4. Black hole: R ≤ 2Gm/c². Combined with step 3, R ≤ 2a, where a = 20 G M_E/c² > 0.
5. Clearing denominators, R/(2d) ≤ a/d_N is equivalent to R·d_N ≤ a·2d. This follows from R·d_N ≤ 2a·d_N and a·d_N ≤ a·d (step 2).
6. Both sides are nonnegative, so squaring keeps the inequality: (R/(2d))² ≤ (a/d_N)². This is lemma `key`, applied in `dark_bound`; `main` puts the pieces together.

## Why the hypothesis is needed
The proof uses three wild parts of the hypothesis: the black-hole clause (radius inside the Schwarzschild radius), the mass window, and capture onto an orbit beyond Neptune. Uniqueness of the shaper is what makes the bound apply to every body that shapes the orbits.

The `needs` theorem does not use an empty world. It uses the witness world from the statement with one change: the unseen body gets radius 100 in place of its Schwarzschild-compatible value. Its dynamics are unchanged, it still captures and still shapes the clustering, and it is still the only shaper. But it is an ordinary extended body, and its intercepted fraction (100/2)² = 2500 is far above the bound (240/53)² ≈ 20.5. So shaping alone does not force darkness. Replacing "black hole" by "rock" breaks the Result.

```lean
/-- Fraction of the Sun's output intercepted at time `t` by a disk of the radius of body `j`
at its heliocentric distance: `π R² / (4 π d²)`. -/
def sunFraction (w : World) (j : Fin w.S.k) (t : ℝ) : ℝ :=
  (w.S.radius j / (2 * ‖w.actual.bpos j t‖)) ^ 2

/-- `(20 G M_E / (c² d_Neptune))²`. -/
def darkBound (S : Setting) : ℝ :=
  (20 * S.G * S.earthMass / S.c ^ 2 / S.neptune) ^ 2

/-- Some unseen body shapes the outer orbits, and every such body now intercepts at most
`(20 G M_E / (c² d_Neptune))²` of the sunlight. -/
def Result (w : World) : Prop :=
  (∃ j, Shapes w j) ∧ ∀ j, Shapes w j → sunFraction w j w.S.now ≤ darkBound w.S
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The two numbered claims do match `Result`: some body shapes the orbits, and every shaper has (R/2d)² ≤ (20GM_E/(c²d_N))² at `now`. The commentary claims more than that. "Wherever it sits on its orbit" is not in `Result`, which only bounds the fraction at time `now`. Capture does give d > d_N on all of [tc, now], but `Result` doesn't state that, and it says nothing about the orbit before tc. "At least ~13 orders of magnitude dimmer in reflected sunlight than a planet of the same mass" is an outside comparison that the theorem doesn't contain. It also treats a black hole's light interception as geometric reflection. A black hole's real capture cross-section is 27π(GM/c²)², not πR², and `sunFraction` is just a disk of the stored `radius`. Because the English claims more than the Lean result, the answer is NO.
- **FROM_WILD.** The proof is a few lines of arithmetic with no physics in it. It combines R ≤ 2Gm/c² (the `IsBlackHole` definition), m ≤ 20 M_E (the `FewEarthMasses` definition) and d_N < d (the last clause of `Captured`, used at `now`), then squares the result. It never uses the dynamics, the orbit clustering, the primordial clause or the energy-capture clause. `Shapes` is only used to pick out the body. In effect it restates the definitions: a black hole of at most 20 Earth masses is smaller than about 9 cm, and an object that small beyond Neptune blocks very little sunlight. The `needs` counterexample, which sets the radius to 100, only shows that `IsBlackHole` is one of the conditions used. It doesn't show anything non-trivial follows from it. The result rests on definitions and basic geometry, not on any physics of the hypothesis.
- **NOVELTY.** Scholtz and Unwin, and the press coverage of their paper, already make this point. They say a black hole of about 5 Earth masses is around 5 cm across (orange, grapefruit or bowling-ball sized) and would be extremely hard to see. They suggest X-ray or gamma-ray annihilation searches if optical and infrared searches come up empty. The specific bound (20GM_E/(c²d_N))² is a trivial number to write down from that, not a new result. Search used: "Planet Nine primordial black hole size grapefruit not visible optical surveys Scholtz Unwin".
- **Verdict:** not worth keeping.

Sources:
- [arXiv:1909.11090](https://arxiv.org/abs/1909.11090v1)
- [ar5iv HTML version](https://ar5iv.arxiv.org/html/1909.11090)
- [APS Physics synopsis](https://physics.aps.org/articles/v13/s97)
- [NOVA (PBS)](https://www.pbs.org/wgbh/nova/article/planet-nine-primordial-black-hole)
- [Yahoo / Popular Mechanics](https://news.yahoo.com/planet-9-actually-black-hole-142200521.html)
- [NBC News](https://nbcnews.com/mach/science/our-solar-system-s-mysterious-planet-9-may-actually-be-ncna1061516)
- [Durham IPPP](https://www.ippp.dur.ac.uk/news/is-planet-9-a-black-hole/)
