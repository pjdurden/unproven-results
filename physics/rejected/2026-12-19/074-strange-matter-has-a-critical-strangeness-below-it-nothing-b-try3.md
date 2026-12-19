# Strange matter has a critical strangeness: below it nothing beats iron, and at it some composition is exactly degenerate with iron

- Hypothesis: #74 Strange matter is the true ground state ([file](../../hypotheses/074-strange-matter-is-the-true-ground-state.md), [Lean](../../formal/H074.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [074-strange-matter-has-a-critical-strangeness-below-it-nothing-b-try3.lean](074-strange-matter-has-a-critical-strangeness-below-it-nothing-b-try3.lean)

## Result
There is a strangeness per baryon s > 0 that acts as a sharp threshold:
1. Every neutral bulk quark composition with fewer than s strange quarks per baryon lies strictly above ⁵⁶Fe in energy per baryon.
2. Some neutral composition with exactly s strange quarks per baryon has exactly the energy per baryon of ⁵⁶Fe.

So quark matter at or below iron needs a strangeness fraction of at least s, which is fixed and nonzero. At the threshold itself there is a composition with the same energy per baryon as iron.

## How it follows from the hypothesis
1. The set N of neutral compositions is closed in ℝ⁴, because it is the intersection of six closed conditions: four sign conditions, baryon number 3, and charge balance. N also lies inside the box [0,3]⁴, so it is bounded (`isClosed_neutral`, `neutral_subset_box`, `isCompact_box`).
2. Let S be the set of points of N with quarkE ≤ E_Fe. S is closed because quarkE is continuous, and it lies inside the box, so S is compact (`isCompact_below`).
3. The Hypothesis gives a neutral composition strictly below iron, so S is not empty. Strangeness is a continuous coordinate, so on S it reaches a minimum value s at some point p* = (a, b, s, d).
4. s > 0. If s were 0, p* would be neutral two-flavour matter at or below iron, which contradicts `ud_unstable`.
5. The threshold: take any neutral composition with ys < s. If its energy were ≤ E_Fe it would be in S, which contradicts the minimality of s. So its energy is strictly above iron.
6. The degeneracy: follow the straight segment from p* to the neutral two-flavour point (1, 2, 0, 0). N is convex, so every point on the segment is neutral, and at parameter t its strangeness is (1−t)s. Energy is continuous along the segment. At t = 0 it is ≤ E_Fe, and at t = 1 it is > E_Fe by `ud_unstable`. The intermediate value theorem gives a t in [0,1] where the energy equals E_Fe exactly.
7. That point is in S, so minimality gives s ≤ (1−t)s. Since s > 0, this forces t = 0. The degenerate point therefore has strangeness exactly s.

## Why the hypothesis is needed
Take a world where quark matter costs a flat 940 MeV per baryon and every nucleus costs 930 MeV. This world satisfies every field of `World`, but no neutral composition has energy equal to the iron value. Clause 2 fails, so Result is false there (`needs`). The background axioms only say that two-flavour matter is heavier than iron. They never place any neutral composition at or below iron. The Hypothesis supplies such a point, and the threshold and the degenerate composition are both built from it.

```lean
/-- Critical strangeness: there is `s > 0` such that every neutral bulk quark composition
with strangeness per baryon below `s` lies strictly above ⁵⁶Fe, and some neutral composition
with strangeness exactly `s` is exactly degenerate with ⁵⁶Fe. -/
def Result (w : World) : Prop :=
  ∃ s : ℝ, 0 < s ∧
    (∀ yu yd ys ye, Neutral yu yd ys ye → ys < s → w.nucE 26 56 < w.quarkE yu yd ys ye) ∧
    ∃ yu yd ye, Neutral yu yd s ye ∧ w.quarkE yu yd s ye = w.nucE 26 56
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:

**MATCH.** The English says what `Result` says. Clause 1 is the strict threshold below s and clause 2 is the exact degeneracy at s, with s > 0. The phrase "quark matter at or below iron needs strangeness at least s" follows directly from clause 1. One wording point: the English says s is "fixed". That only means some s exists. Nothing in `Result` makes s unique or ties it to physics beyond being a minimum. This is not an overclaim.

**FROM_WILD.** The answer is NO for four reasons.

1. **The hypothesis is only used to make a set non-empty.** The derivation takes one thing from `Hypothesis`: there is a neutral composition with quarkE ≤ E_Fe. It never uses the global-minimiser clause (∀ a b c d …). The rest is general mathematics. A continuous function on a compact convex polytope is above a level on one face (ys = 0, from `ud_unstable`) and at or below it somewhere. Minimising one coordinate over the sublevel set gives the threshold. The intermediate value theorem along a segment gives the degenerate point. None of this is about strange matter. You could swap "strangeness" for any coordinate and "iron" for any level.

2. **It is close to a restatement.** Under the `World` axioms, `Result` is equivalent to "∃ neutral composition with quarkE ≤ E_Fe". Clause 2 gives such a point directly. The converse is the proof above. So `Result` is a weaker form of the hypothesis rewritten in topological terms. It is not a new consequence.

3. **The physics in it is thin.**
   - The "critical strangeness" s is defined as a minimum, so the threshold in clause 1 holds by definition.
   - The degeneracy point is a level-set crossing of an arbitrary continuous function. It is not a physical phase-coexistence statement.
   - quarkE is a free function of an arbitrary composition at zero pressure. There is no β-equilibrium, no mass of the strange quark, no bag constant and no density. So s says nothing quantitative, and it cannot be compared with the f_s or Y_s stability windows in the literature.
   - The `needs` countermodel only shows that some point at or below iron is required. It does not show that the wild content (the true ground state below iron) is doing real work.

4. **Hostile verdict: not worth keeping.** It is a correct but empty compactness-and-IVT lemma placed on top of the Bodmer–Witten premise.

**NOVELTY.** I ran one standard search: "strange quark matter minimum strangeness fraction stability relative to iron 930 MeV critical strangeness per baryon". The results cover the 930 MeV iron benchmark, the bag-constant window (145 < B^1/4 < 162 MeV) and about 100 MeV of gain from adding a third flavour. None of them states an abstract "critical strangeness" with an exact degeneracy. Strangeness-fraction stability analyses (Farhi–Jaffe, f_s windows) are standard. They are quantitative and model-based, unlike this abstract version. I found nothing matching this exact formulation, but the lack of a match reflects how trivial the formulation is, not novel physics.

Sources:
- [Strange Quark Matter and Compact Stars (astro-ph/0407155)](https://arxiv.org/pdf/astro-ph/0407155)
- [Dense matter in compact stars – pedagogical introduction (1001.3294)](https://arxiv.org/pdf/1001.3294)
- [Physics and Astrophysics of Strange Quark Matter (astro-ph/9809032)](https://arxiv.org/pdf/astro-ph/9809032)
- [Quark Matter, Massive Stars and Strange Planets (astro-ph/9604035)](https://arxiv.org/pdf/astro-ph/9604035)
