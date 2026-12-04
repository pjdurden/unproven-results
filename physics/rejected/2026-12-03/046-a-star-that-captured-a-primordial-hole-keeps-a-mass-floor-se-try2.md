# A star that captured a primordial hole keeps a mass floor set by the hole's pre-collapse mass and its Eddington mass

- Hypothesis: #46 Some stars have black holes in their cores ([file](../../hypotheses/046-some-stars-have-black-holes-in-their-cores.md), [Lean](../../formal/H046.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [046-a-star-that-captured-a-primordial-hole-keeps-a-mass-floor-se-try2.lean](046-a-star-that-captured-a-primordial-hole-keeps-a-mass-floor-se-try2.lean)

## Result
Some star and some black hole satisfy all of the following:

1. The hole already existed, with positive mass m₀, when the star's parent cloud began to collapse.
2. At that moment the hole was outside the future core in a geometric sense: the hole's distance from the cloud centre plus its Schwarzschild radius was at least the core radius.
3. At some time t in the star's life, accretion onto that hole radiates a positive power L_acc.
4. From t until the star dies, the star's total mass at every later moment is strictly greater than both m₀ and κ L_acc(t) / (4πGc).

The second bound is the Eddington mass of the accretion power. So once such a star has shone by accretion at some level, its mass loss can never take it below the mass that the Eddington limit would need to produce that power. It also cannot drop below the mass the hole had before the star existed.

## How it follows from the hypothesis
1. Primordial means the hole formed by `tEarly`, and `tEarly` is before the collapse onset. So the hole existed at the onset, and `m_pos` makes its mass there positive.
2. At the onset the hole is not in the core. It already exists at that time, so the only way to fail `InCore` is the geometric condition. This gives the inequality in point 2.
3. Lemma `hole_mass_mono`: after its formation a hole never loses mass. Its rate of growth (1 − eff)·acc is nonnegative. The mean value theorem (`exists_hasDerivAt_eq_slope`) turns that into m(x) ≤ m(y) whenever formed < x ≤ y.
4. Capture at birth keeps the hole inside the core from some time t_c ≤ birth until the star stops. At the time t given by the hypothesis, the Eddington bound gives κ·L_acc ≤ 4πGc·m(t). Equivalently, κ L_acc / (4πGc) ≤ m(t).
5. Take any t' in [t, stop]. The hole is still in the core at t', so `m_lt` gives m(t') < M(t'). By step 3, m₀ ≤ m(t') and m(t) ≤ m(t'). Putting these with step 4 gives both bounds.

## Why the hypothesis is needed
The bound depends on three parts of the hypothesis:
- The hole being primordial is what makes it exist, with positive mass, at the collapse onset.
- Capture lasting to the end of the stellar phase is what lets the bound hold at every later time, not just at one instant.
- Positive accretion is what makes the Eddington floor nonzero.

In the toy world `demoW 0` every modelling assumption holds, but no hole accretes. There no star has a hole with positive accretion power, so the Result fails.

```lean
/-- A star and a hole: the hole already existed, with positive mass, when the star's cloud
began to collapse, and then lay geometrically outside the core. At some moment of the star's
life the hole radiates positive accretion power, and from then until the star dies the star
always weighs more than both the pre-collapse hole mass and the Eddington mass of that power. -/
def Result (w : World) : Prop :=
  ∃ (s : Fin w.D.nS) (b : Fin w.D.nH),
    0 < w.D.m b (w.D.onset s) ∧
    w.D.coreR s (w.D.onset s) ≤
      sep (w.D.pos b (w.D.onset s)) (w.D.centre s (w.D.onset s))
        + 2 * w.D.G * w.D.m b (w.D.onset s) / w.D.c ^ 2 ∧
    ∃ t : ℝ, t ∈ Set.Icc (w.D.birth s) (w.D.stop s) ∧ 0 < w.D.Lacc b t ∧
      ∀ t' ∈ Set.Icc t (w.D.stop s),
        w.D.m b (w.D.onset s) < w.D.M s t' ∧
        w.D.kappa * w.D.Lacc b t / (4 * Real.pi * w.D.G * w.D.c) < w.D.M s t'
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH: the English claims more than Result says.**
  - The title says "a star that captured a primordial hole". Result does not mention capture, primordiality, the core after the onset, or OrdinaryLooking.
  - Point 1 says "the hole already existed … at the onset". Result only gives `0 < m b (onset s)`. Nothing in World makes positive mass imply `formed b ≤ onset`, because `m_pos` only goes one way. Existence is used in the derivation but is not part of Result's statement.
  - The phrase "outside the future core" is written as a disjunction-free geometric inequality. That is acceptable. But the explanation that "its mass loss can never take it below…" turns a bound that holds from one time t onward into a general physical lesson.
- **FROM_WILD: Result is the modelling axioms written out again.**
  - Bound (a), m₀ < M(t'), is `m_lt` combined with monotone hole growth. That growth comes from `growth`, `eff_lt` and `acc_nonneg` through the mean value theorem.
  - Bound (b), κL_acc/(4πGc) < M(t'), is the `eddington` axiom rearranged, then chained through `m_lt` and monotonicity.
  - The hypothesis only supplies the witnesses s, b and t, plus "inside the core on [t, stop]" so the axioms can be applied.
  - The wild content goes unused. Nothing depends on the star looking ordinary, on accretion powering part of the luminosity (L_acc < L), on abnormal evolution, or on collapse into a sub-solar hole. "Primordial" only serves to make m(onset) > 0.
  - Any World with a hole that sits in a core from some time until the star stops, and accretes at that time, gives the same result. The hole could be non-primordial if it formed before the onset. The fact that the `demoW 0` counterexample exists shows only that some accretion is needed. It does not show that anything wild is needed.
  - In physical terms, "the star is heavier than the hole inside it, and heavier than the Eddington mass of the hole's accretion power" is trivial. The Eddington limit is itself an input here, and its validity inside stellar cores is disputed (arXiv 1906.05950, 2606.02726).
- **NOVELTY: the content is already known.** Hawking-star models treat Eddington-capped accretion luminosity and a hole mass below the star mass as standard inputs. Caplan, Bellinger et al. (2312.07647) compute the Bondi–Eddington transition (about 2×10⁻¹⁰ M☉ in the solar core), and 2406.02726 uses L_BH = min(Bondi, Eddington). This is textbook Eddington-mass reasoning, not a new consequence.
- **Search run:** one standard web search for "Hawking stars primordial black hole star core Eddington limit accretion luminosity".
- **Verdict: not worth keeping.**

Sources:
- [Caplan et al., Is there a black hole in the center of the Sun? (arXiv 2312.07647)](https://arxiv.org/pdf/2312.07647)
- [ar5iv version](https://ar5iv.labs.arxiv.org/html/2312.07647)
- [Sub-Chandrasekhar BHs via Hawking stars in UFDs (arXiv 2406.17052)](https://arxiv.org/pdf/2406.17052)
- [Asteroid-mass PBH constraints (arXiv 1906.05950)](https://arxiv.org/pdf/1906.05950)
- [Accretion of PBHs in stellar interiors (arXiv 2606.02726)](https://arxiv.org/pdf/2606.02726)
- [PBH capture by stars and induced collapse (arXiv 2205.13003)](https://arxiv.org/pdf/2205.13003)
