# A captured few-Earth-mass black hole beyond Neptune intercepts less than 400 (G M_E / (c² r_N))² of the Sun's light

- Hypothesis: #100 Planet Nine is a primordial black hole ([file](../../hypotheses/100-planet-nine-is-a-primordial-black-hole.md), [Lean](../../formal/H100.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [100-a-captured-few-earth-mass-black-hole-beyond-neptune-intercep-try3.lean](100-a-captured-few-earth-mass-black-hole-beyond-neptune-intercep-try3.lean)

## Result
Take a Solar System that satisfies the hypothesis. Then some body shapes the outer orbits. Any body that shapes them has a geometric cross-section πR². Today that cross-section catches only a small part of the Sun's output, which is spread over a sphere of area 4πd² at the body's distance d. That part is

R² / (4 d²) < 400 · (G M_E / (c² r_N))²,

where M_E is the Earth mass and r_N is Neptune's heliocentric distance. With real values the bound is about 10⁻²⁷. A rocky or icy body of the same mass at the same distance would catch about 10⁻⁹ to 10⁻⁸. So under the hypothesis, the body shaping the outer orbits must be optically dark, by roughly eighteen orders of magnitude compared with an ordinary planet.

## How it follows from the hypothesis
1. The hypothesis gives a body j that shapes the outer orbits, so the first part of the Result holds. It also says j is the only such body, so any shaping body i is j.
2. **Black hole:** R ≤ 2 G m / c², so R c² ≤ 2 G m.
3. **A few Earth masses:** m ≤ 20 M_E. With step 2 this gives R c² ≤ 40 G M_E.
4. **Captured:** after the capture time t_c the body stays beyond Neptune up to the present, so d = |x_j(now)| > r_N.
5. From steps 3 and 4: R c² r_N ≤ 40 G M_E r_N < 40 G M_E d. So R/d < 40 G M_E / (c² r_N).
6. R/d is nonnegative, so squaring keeps the inequality. Since R²/(4d²) = (R/d)²/4, this gives the bound 400 (G M_E/(c² r_N))².

## Why the hypothesis is needed
The counterexample reuses the frozen witness world. Its orbits, forces, clustering and counterfactual history are all unchanged, so the body still shapes the outer orbits. The only change is the body's radius: it is 100, so the body is no longer inside its Schwarzschild radius. The body is at distance 1, so it intercepts 100²/4 = 2500 of the sunlight. In that world the bound is 400·(12/53)², about 20.5, so the Result fails. The argument uses the black-hole clause, the mass range and the capture beyond Neptune. Only together do they turn "something unseen shapes the orbits" into a quantitative statement that the body is dark.

```lean
/-- Fraction of the Sun's output caught by the geometric cross-section of body `j` today:
`π R² / (4 π d²)`. -/
def interceptFraction (w : World) (j : Fin w.S.k) : ℝ :=
  w.S.radius j ^ 2 / (4 * ‖w.actual.bpos j w.S.now‖ ^ 2)

/-- Some body shapes the outer orbits, and every such body today intercepts less than
`400 (G M_E / (c² r_N))²` of the solar output. -/
def Result (w : World) : Prop :=
  (∃ j, Shapes w j) ∧ ∀ j, Shapes w j →
    interceptFraction w j < 400 * (w.S.G * w.S.earthMass / (w.S.c ^ 2 * w.S.neptune)) ^ 2
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**Match.** The headline sentence matches `Result`: some body shapes the orbits, and every body that does has R²/(4d²) < 400(GM_E/(c²r_N))². The English text then adds numbers that `Result` does not contain, and some of them are wrong:
- **The bound itself is roughly right.** GM_E/c² ≈ 4.4 mm and r_N ≈ 4.5×10¹² m, which gives about 4×10⁻²⁸. That is close enough to the stated 10⁻²⁷.
- **The ordinary-planet comparison is wrong.** A few-Earth-mass rocky or icy body has R ≈ 10⁷ m. At Neptune's distance it would catch about 10⁻¹², and at Planet Nine's distance (about 400–800 AU) about 10⁻¹⁵. The text says 10⁻⁹ to 10⁻⁸, so "eighteen orders of magnitude" is overstated.
- **"Optically dark" is not what the Lean proves.** `interceptFraction` only measures geometric cross-section. It says nothing about reflectivity, photon capture (a black hole absorbs over about 27πG²M²/c⁴, more than πR_s²), Hawking emission or accretion glow. "Dark" is an interpretation the formal result does not support.

The English text therefore claims more than `Result`, and part of that extra is numerically false. That makes MATCH a NO.

**From the wild part.** The proof uses only three conjuncts of the hypothesis: R ≤ 2Gm/c², m ≤ 20 M_E, and d > r_N. The rest is a line of algebra. The physics content is "a black hole of a few Earth masses is a few centimetres across, so at trans-Neptunian distances its geometric cross-section is negligible." That is the definition of the Schwarzschild radius combined with an inverse-square dilution factor. It is a direct instantiation of the definitions and says nothing about whether the object is primordial, was captured, or caused the clustering. The counterexample only removes the black-hole clause, which shows the result is just that clause restated.

**Novelty.** The point that the object is about 5 cm across and invisible to optical or infrared searches is the founding premise of Scholtz and Unwin. It is why they propose looking for annihilation signals in X-rays and gamma rays, and why Witten and others proposed tiny-probe flybys. Popular coverage gives the size as orange-, grapefruit- or ball-sized and stresses that visible and infrared searches would fail. The search did not find this exact algebraic bound written out, but its content is the paper's starting assumption, not a new result.

Sources:
- [arXiv 1909.11090 (Scholtz & Unwin)](https://arxiv.org/abs/1909.11090v1)
- [ar5iv HTML version](https://ar5iv.arxiv.org/html/1909.11090)
- [APS Physics synopsis](https://physics.aps.org/articles/v13/s97)
- [PBS NOVA](https://www.pbs.org/wgbh/nova/article/planet-nine-primordial-black-hole)
- [Yahoo/Popular Mechanics](https://news.yahoo.com/planet-9-actually-black-hole-142200521.html)
- [NBC News](https://nbcnews.com/mach/science/our-solar-system-s-mysterious-planet-9-may-actually-be-ncna1061516)
- [Durham IPPP](https://www.ippp.dur.ac.uk/news/is-planet-9-a-black-hole/)
