# Stable quark matter needs at least a minimum amount of strangeness, and fills a window of strangeness values

- Hypothesis: #74 Strange matter is the true ground state ([file](../../hypotheses/074-strange-matter-is-the-true-ground-state.md), [Lean](../../formal/H074.lean))
- Date: 2026-11-26
- Status: REJECTED
- Lean: [074-stable-quark-matter-needs-at-least-a-minimum-amount-of-stran-try2.lean](074-stable-quark-matter-needs-at-least-a-minimum-amount-of-stran-try2.lean)

## Result
If the hypothesis holds, there is a number s_min > 0 with two properties:

1. **Strangeness floor.** Any neutral bulk quark matter whose energy per baryon is at or below that of ⁵⁶Fe has at least s_min strange quarks per baryon. A small amount of strangeness is never enough. There is a fixed gap between two-flavour matter and the first composition that is as stable as iron.
2. **Strangeness window.** There is a whole interval of strangeness values [s1, s2] with s1 < s2. For every s in it, some neutral composition with exactly s strange quarks per baryon has lower energy per baryon than every nucleus. Absolute stability does not depend on fine-tuning the composition. Because of property 1, the window lies at or above s_min.

The Lean file also proves the converse, Result → Hypothesis. Given the background axioms, this property of the stability region is therefore equivalent to the Bodmer–Witten hypothesis.

## How it follows from the hypothesis
1. The set of neutral compositions is closed, since it is cut out by continuous equalities and inequalities. It also sits inside the box [0,3]⁴: from `yu+yd+ys = 3` with nonnegative entries, and `3 ye = 2yu - yd - ys ≤ 6`. So it is compact (`isCompact_NSet`).
2. The hypothesis gives a neutral ground state g with E(g) < E(⁵⁶Fe). Its strangeness is positive: if ys = 0, `ud_unstable` would put E(g) above iron.
3. K is the set of neutral compositions with E ≤ E(⁵⁶Fe). It is a closed subset of a compact set, because `quarkE` is continuous, so K is compact. By step 2 it contains g, so it is nonempty. The continuous function ys therefore attains its minimum on K at some point m, and s_min is the strangeness of m.
4. s_min > 0: if m had ys = 0, it would be neutral two-flavour matter with energy at or below iron, which contradicts `ud_unstable`. Minimality on K is exactly the strangeness floor.
5. Window: move from g along the direction (0, +t, -t, 0), which swaps strange quarks for down quarks. Both have charge -1/3, so every point on this path is neutral. The energy along the path is continuous in t and lies below iron at t = 0. So it stays below iron on a ball of radius ε (`isOpen_lt`, `Metric.isOpen_iff`).
6. Let δ = min(ε/2, ys/2). For every s in [ys - δ, ys], the composition (yu, yd + ys - s, s, ye) is neutral with s > 0 and lies below iron. By `fe_min` it then lies below every nucleus.
7. Converse: the window gives a neutral point below iron. By Weierstrass on the compact neutral set, `quarkE` has a global minimiser, and that minimiser lies below iron. This is the Hypothesis.

## Why the hypothesis is needed
Without the hypothesis, the window can be empty. Take the `notAlways` world, where every quark composition sits at 940 MeV above iron at 930 MeV. Nothing there is below any nucleus, so Result fails. `needs` follows from `reverse` applied to `notAlways`. The strangeness floor alone would hold without the hypothesis (from compactness and `ud_unstable`). The window, and the guarantee that the floor actually bounds a stable region rather than an empty set, both require strange matter below iron. The converse shows that Result carries exactly the hypothesis's content. The ground-state minimality clause adds nothing beyond "some neutral matter is below iron", because the neutral set is compact.

```lean
/-- Absolutely stable quark matter has a positive strangeness floor `smin`, and stable compositions
below every nucleus fill a whole window `[s1, s2]` of strangeness per baryon. -/
def Result (w : World) : Prop :=
  ∃ smin : ℝ, 0 < smin ∧
    (∀ yu yd ys ye, Neutral yu yd ys ye → w.quarkE yu yd ys ye ≤ w.nucE 26 56 → smin ≤ ys) ∧
    ∃ s1 s2 : ℝ, s1 < s2 ∧ ∀ s, s1 ≤ s → s ≤ s2 →
      ∃ yu yd ye, Neutral yu yd s ye ∧ ∀ Z A, w.bound Z A → w.quarkE yu yd s ye < w.nucE Z A
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**Recommendation: don't keep it.** Result is the hypothesis restated, plus some standard topology.

**MATCH.** Parts 1 and 2 of the English do match `Result`:
- The positive floor `smin` matches.
- The window `[s1, s2]` of neutral compositions below every nucleus matches.
- "The window lies at or above s_min" follows from `fe_bound`.

But the English claims more than `Result` states. It says the file proves Result → Hypothesis and that the two are equivalent. Neither the `reverse` theorem nor `isCompact_NSet` appears in the code I was given, so I couldn't check them. It also says Result shows that stability "does not depend on fine-tuning the composition." That reads physics into what is only an ε-interval from continuity. Since unsure means NO, I answered NO.

**FROM_WILD.** The write-up itself says Result is equivalent to the Hypothesis, given the background axioms. That makes it a restatement, not a consequence. Taking each part:
- **Floor:** this comes from compactness of the neutral set, continuity of `quarkE`, and `ud_unstable`. Those are modelling assumptions. The write-up admits the floor holds without the hypothesis, where it is true but vacuous.
- **Window:** this is just "the set where energy is below iron is open." That follows from the assumed continuity, applied to the one point the hypothesis supplies.
- **Role of the hypothesis:** it is used only to supply one neutral point with E < E(⁵⁶Fe). The ground-state minimality clause is never used. The wild physics does no real work: there is no equation of state, no β-equilibrium dynamics, and no bag model.
- **Conclusion:** "There is a strange composition below iron, so a small interval of them is too, and two-flavour matter isn't one" is not a new result.

**NOVELTY.** The standard literature already has this. It plots energy per baryon against strangeness fraction, with two-flavour matter above 930 MeV and a minimum around f_s ≈ 0.7–1 for m_s ≈ 150 MeV. A positive strangeness floor and an open window of stable compositions are implicit in any such curve.
- Search: "strange quark matter absolute stability minimum strangeness fraction window two-flavor unstable"
- Physics of Strange Matter gives the energy-vs-strangeness-fraction minimum near 0.7, shifting toward 1 with Coulomb effects: https://arxiv.org/pdf/nucl-th/9801062
- Absolute stability means below about 930 MeV, and u/d matter must sit above the nucleon energy: https://arxiv.org/pdf/hep-ph/9706291 and https://arxiv.org/pdf/astro-ph/9708092
- Strangelets review: https://arxiv.org/pdf/nucl-ex/0605010
- Bag-constant stability window: https://web3.arxiv.org/pdf/nucl-th/9611052
