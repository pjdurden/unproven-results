# A hole captured by a Hawking star is reached by the core edge faster than its horizon grows

- Hypothesis: #46 Some stars have black holes in their cores ([file](../../hypotheses/046-some-stars-have-black-holes-in-their-cores.md), [Lean](../../formal/H046.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [046-a-hole-captured-by-a-hawking-star-is-reached-by-the-core-edg-try3.lean](046-a-hole-captured-by-a-hawking-star-is-reached-by-the-core-edg-try3.lean)

## Result

Assume some star captured a primordial black hole at birth and later looks ordinary while that hole radiates accretion power. Then there is a star s, a hole b and two times t1 < t2 ≤ birth(s), both after the hole formed, such that:

1. The hole's mass did not decrease between t1 and t2.
2. The gap between the hole and the core edge closed by more than the hole's Schwarzschild radius grew. Write sep for the distance from the hole to the star's centre, coreR for the core radius, and r_s = 2Gm/c² for the Schwarzschild radius. Then

   (sep − coreR)(t2) + (r_s(t2) − r_s(t1)) < (sep − coreR)(t1).

3. At some time during the stellar phase, the same hole sits in the core and radiates strictly positive accretion power.

In words: the hole did not end up inside the core by changing its own size. The geometry had to change. Either the hole fell in relative to the centre, or the core grew outward over it, and the gap closed by strictly more than the horizon grew. This had to happen while the cloud was still collapsing, before the star was born.

## How it follows from the hypothesis

1. Unpack the hypothesis. It gives a star s, a hole b with formed(b) ≤ tEarly, a capture time tc in [onset(s), birth(s)] with the hole in the core on all of [tc, stop(s)], and a time t in [birth, stop] with Lacc(b, t) > 0.
2. Primordial origin plus `early` gives formed(b) < onset(s). So the hole already exists when collapse begins. This means "not in the core at onset" can only fail through the geometric inequality: sep(onset) + r_s(onset) ≥ coreR(onset).
3. Since tc ≤ birth < stop, the hole is in the core at tc: sep(tc) + r_s(tc) < coreR(tc).
4. The hole is outside the core at onset and inside at tc, so tc ≠ onset, which gives onset < tc.
5. Hole masses cannot decrease. The `growth` law with 0 ≤ 1 − eff and acc ≥ 0 gives a nonnegative derivative on (formed(b), ∞). The mean-value monotonicity theorem `monotoneOn_of_deriv_nonneg` then gives m(onset) ≤ m(tc).
6. Subtracting the inequality of step 2 from that of step 3 gives the gap inequality with t1 = onset and t2 = tc.
7. The time t from step 1 lies in [birth, stop], which is inside [tc, stop]. So the hole is in the core at t and Lacc(b, t) > 0.

## Why the hypothesis is needed

The toy world `demoW 0` satisfies every axiom in `World`. In it, the only hole has accretion strength 0, so Lacc is 0 at all times and no hole ever radiates inside a star. Result fails there.

Each part of the hypothesis does work in the proof:
- Primordial origin makes the hole exist at collapse onset, so its absence from the core there is a statement about geometry.
- Capture at birth gives the before and after configurations.
- The growth law rules out "the hole got smaller and slipped in".

```lean
/-- A star and a hole such that, between two moments `t1 < t2` before the star's birth
(both after the hole formed), the hole's mass does not decrease and yet the gap between
the hole and the core edge closes by more than the growth of its Schwarzschild radius;
later, during the stellar phase, the hole sits in the core with positive accretion power. -/
def Result (w : World) : Prop :=
  ∃ (s : Fin w.D.nS) (b : Fin w.D.nH) (t1 t2 : ℝ),
    w.D.formed b < t1 ∧ t1 < t2 ∧ t2 ≤ w.D.birth s ∧
    w.D.m b t1 ≤ w.D.m b t2 ∧
    sep (w.D.pos b t2) (w.D.centre s t2) - w.D.coreR s t2
      + (2 * w.D.G * w.D.m b t2 / w.D.c ^ 2 - 2 * w.D.G * w.D.m b t1 / w.D.c ^ 2)
      < sep (w.D.pos b t1) (w.D.centre s t1) - w.D.coreR s t1 ∧
    ∃ t ∈ Set.Icc (w.D.birth s) (w.D.stop s), w.D.InCore s b t ∧ 0 < w.D.Lacc b t
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English claim tracks Result closely. Result gives times with formed(b) < t1 < t2 ≤ birth(s) and says the mass did not decrease, m(t1) ≤ m(t2). It says (sep − coreR)(t2) + (r_s(t2) − r_s(t1)) < (sep − coreR)(t1). And it says the same hole is later in the core with Lacc > 0 at some time in [birth, stop]. The title and the "In words" gloss ("the geometry had to change… while the cloud was still collapsing") are fair readings of t2 ≤ birth plus the inequality. They are interpretation, but they do not claim more than Result.
- **FROM_WILD.** Result is essentially the definition of `CapturedAtBirth` restated, plus one modelling axiom:
  - "Not InCore at onset" together with "InCore at tc" is exactly the before/after pair of geometric inequalities. Subtracting them gives clause 2 with t1 = onset and t2 = tc.
  - Mass monotonicity comes from the `growth`, `acc_nonneg` and `eff_lt` axioms in World, not from the hypothesis.
  - `Primordial` is used only to make sure the hole already exists at onset, so that "not InCore" fails geometrically. That is decorative. Any hole formed before onset would do, and nothing about early-universe origin matters.
  - Clause 3 copies the hypothesis's own Lacc > 0 witness, using the containment [birth, stop] ⊆ [tc, stop].
  - The wild parts (that the star looks ordinary while being powered partly by accretion, and that it evolves abnormally) play no role. `OrdinaryLooking` and Lacc < L are unused.
  - Physically, the content is "an object that was outside a region and later inside it, without shrinking, got there because the separation changed." That is trivial bookkeeping, not a consequence of the Hawking-star hypothesis.
  - The `demoW 0` countermodel only shows the existential witness is needed. It does not show the wild content is.
- **NOVELTY.** The physical picture is already the premise of the source literature. PBHs are captured during star formation, as the collapsing cloud envelops them; stars are unlikely to capture them later; and the hole then sits and accretes in the core. The "result" adds nothing beyond that set-up. I searched for "Hawking stars primordial black hole captured during star formation core accretion Bellinger Caplan":
  - [arXiv:2312.07647](https://arxiv.org/abs/2312.07647), [ar5iv HTML](https://ar5iv.labs.arxiv.org/html/2312.07647) ,  Caplan, Bellinger & Santarelli, "Is there a black hole in the center of the Sun?" (captured at formation; the Sun probably has none)
  - [Springer: Ap&SS article (10.1007/s10509-024-04270-1)](https://link.springer.com/article/10.1007/s10509-024-04270-1) ,  the same paper as published
  - [arXiv:2406.17052](https://arxiv.org/html/2406.17052v2) ,  Santarelli, Caplan & Bellinger (2024): Hawking stars making sub-Chandrasekhar black holes and red stragglers; "stars are unlikely to capture PBHs after formation"
- **Verdict:** not worth keeping. It is a definitional unpacking with a trivial use of the hypothesis.
