# Some electrically neutral strange quark matter has exactly the energy per baryon of iron

- Hypothesis: #74 Strange matter is the true ground state ([file](../../hypotheses/074-strange-matter-is-the-true-ground-state.md), [Lean](../../formal/H074.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [074-some-electrically-neutral-strange-quark-matter-has-exactly-t-try1.lean](074-some-electrically-neutral-strange-quark-matter-has-exactly-t-try1.lean)

## Result
In any World where the hypothesis holds, there is a composition `(yu, yd, ys, ye)` of electrically neutral bulk quark matter that has a strictly positive strange content `ys > 0`. Its energy per baryon is exactly that of ⁵⁶Fe.

So the line between "quark matter is unstable relative to iron" and "quark matter is stable relative to iron" is crossed at a nonzero strangeness. On this line, converting iron into this strange matter releases no energy and costs none.

## How it follows from the hypothesis
1. Under the hypothesis, the proven consequence `metastable` gives a neutral ground state `G = (yu, yd, ys, ye)` with `ys > 0`. That state lies below every bound nucleus. Since ⁵⁶Fe is bound, the energy of `G` is less than the energy of iron.
2. The composition `P₀ = (1, 2, 0, 0)` is neutral two-flavour matter with the neutron's flavour content. The background premise `ud_unstable` puts its energy above iron.
3. Take the straight segment `P(t) = P₀ + t (G − P₀)` for `t ∈ [0,1]`. Every constraint in `Neutral` is either a linear equation or a sign condition kept under convex combination. So every `P(t)` is neutral, and its strangeness is `t·ys`. (In the proof: `nlinarith` for the sign conditions, `linear_combination` for the baryon-number and charge equations.)
4. The function `t ↦ quarkE(P(t))` is the continuous `quarkE` composed with a continuous path, so it is continuous. It starts above the iron energy at `t = 0` and ends below it at `t = 1`. The intermediate value theorem (`intermediate_value_Icc'`) gives a `t ∈ [0,1]` where it equals the iron energy exactly.
5. That `t` cannot be 0, because at `t = 0` the energy is strictly above iron by step 2. So `t > 0`, and the strangeness `t·ys` is positive by `mul_pos`.

## Why the hypothesis is needed
Every World already has neutral two-flavour matter above iron. Without the hypothesis, nothing forces any neutral composition to reach iron's energy. In the World from `notAlways`, every neutral composition has energy 940 MeV and iron has 930 MeV, so no composition is degenerate with iron and the Result fails (`needs`). The hypothesis supplies the endpoint below iron, and the intermediate value theorem needs that endpoint.

```lean
/-- There exists electrically neutral bulk quark matter with a nonzero strange content whose
energy per baryon is exactly that of iron-56. -/
def Result (w : World) : Prop :=
  ∃ yu yd ys ye, Neutral yu yd ys ye ∧ 0 < ys ∧ w.quarkE yu yd ys ye = w.nucE 26 56
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** Result says: there is a neutral composition with ys > 0 whose quarkE equals the iron energy exactly. The English headline and Result section say the same thing. The extra prose ("the line is crossed at nonzero strangeness", "converting iron releases no energy and costs none") is interpretation. It isn't proved, and the "costs none" part quietly ignores that weak flavour changes are needed. I'm still counting it as a match.
- **From wild (NO).** The hypothesis is only used to supply one endpoint below iron. The proof is just the intermediate value theorem (IVT):
  - The endpoint above iron comes from the modelling premise `ud_unstable`.
  - Continuity of `quarkE` on all compositions is an assumption written into `World`.
  - Any continuous function that is above a value at one point and below it at another hits that value somewhere in between.
  - So the Result is the hypothesis's "something is below iron" weakened to "something equals iron", using two modelling assumptions. The `notAlways` example only shows the hypothesis can't be dropped. That doesn't make the result depend on it in any meaningful way.
  - Physically the degenerate point means nothing. It is an off-equilibrium, fixed-composition energy at an arbitrary spot on a straight segment. Its existence comes from the convex parameterisation and continuity, not from Bodmer–Witten physics.
  - It's a trivial corollary, not a new consequence.
- **Novelty (KNOWN).** In the literature the stability window is set exactly by where E/A = 930 MeV (iron):
  - Two-flavour matter must sit above that line, and three-flavour (strange) matter below it.
  - In the MIT bag model this gives roughly 145 MeV < B^{1/4} < 162 MeV.
  - The extra strange Fermi sea is what lowers the energy.
  - So "strange matter degenerate with iron" is the textbook boundary of the window. Saying an intermediate composition sits exactly at 930 MeV is a direct IVT restatement of that.
  - Search used: "strange quark matter stability window energy per baryon equals 930 MeV iron boundary strangeness fraction". No source gives a specific strangeness fraction at the boundary, but the concept itself is standard.
- **Verdict:** Not worth keeping.

Sources:
- [Physics and Astrophysics of Strange Quark Matter (astro-ph/9809032)](https://arxiv.org/pdf/astro-ph/9809032)
- [Strange Quark Matter and Compact Stars (astro-ph/0407155)](https://arxiv.org/pdf/astro-ph/0407155)
- [Magnetized strange quark matter… (1902.02717)](https://arxiv.org/pdf/1902.02717)
- [Dense matter in compact stars (1001.3294)](https://arxiv.org/pdf/1001.3294)
- [Internal Constitution of Neutron and Strange Stars (astro-ph/9706236)](https://arxiv.org/pdf/astro-ph/9706236)
