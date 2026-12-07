# Bulk quark matter that can compete with iron needs a minimum strange-quark fraction above zero

- Hypothesis: #74 Strange matter is the true ground state ([file](../../hypotheses/074-strange-matter-is-the-true-ground-state.md), [Lean](../../formal/H074.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [074-bulk-quark-matter-that-can-compete-with-iron-needs-a-minimum-try2.lean](074-bulk-quark-matter-that-can-compete-with-iron-needs-a-minimum-try2.lean)

## Result
There is a strangeness threshold s > 0 per baryon with three properties.
1. Every electrically neutral bulk quark-matter composition whose energy per baryon is at or below that of ⁵⁶Fe has at least s strange quarks per baryon.
2. The threshold is sharp: some neutral composition with exactly s strange quarks per baryon is at or below iron.
3. Some neutral composition lies strictly below iron.

So stable strange matter can't contain only a trace of strangeness. Compositions at or below iron are separated from the ordinary (u,d) sector by a gap of finite width.

## How it follows from the hypothesis
1. The neutral compositions form a compact set in ℝ⁴. The set is closed because it is cut out by non-strict inequalities and linear equations. It is bounded because each of yu, yd, ys lies in [0,3] and ye lies in [0,2].
2. The hypothesis gives a neutral composition strictly below iron. So the set K of neutral compositions with energy at or below iron is nonempty. K is also compact, because it is the intersection of a compact set with a closed sublevel set of the continuous energy function.
3. The strangeness coordinate ys is continuous, so it attains a minimum s on K at some composition m. That gives properties 1 and 2.
4. Suppose s = 0. Then m would be a neutral two-flavour composition at or below iron. This contradicts the background premise that neutral u,d matter lies above iron. So s > 0.
5. Property 3 is the below-iron composition supplied by the hypothesis.
6. Converse: if some neutral composition is below iron, compactness gives a global minimiser of the energy over all neutral compositions. That minimiser is below iron, so the hypothesis holds. In every `World`, the Result is therefore equivalent to the hypothesis.

## Why the hypothesis is needed
Take the world from `notAlways`, where every quark composition has 940 MeV and iron has 930 MeV. No neutral quark matter is below iron, so property 3 fails. `needs` is proved by using this world together with the converse. Without the hypothesis, properties 1 and 2 also have nothing to refer to: there are no stable compositions, so there is no threshold to attain.

```lean
/-- There is a strangeness fraction `s > 0` such that every electrically neutral bulk quark
composition at or below iron in energy per baryon has at least `s` strange quarks per baryon.
The bound is attained, and some neutral composition lies strictly below iron. -/
def Result (w : World) : Prop :=
  ∃ s : ℝ, 0 < s ∧
    (∀ yu yd ys ye, Neutral yu yd ys ye → w.quarkE yu yd ys ye ≤ w.nucE 26 56 → s ≤ ys) ∧
    (∃ yu yd ye, Neutral yu yd s ye ∧ w.quarkE yu yd s ye ≤ w.nucE 26 56) ∧
    (∃ yu yd ys ye, Neutral yu yd ys ye ∧ w.quarkE yu yd ys ye < w.nucE 26 56)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English claim states what `Result` says: a threshold s > 0, every neutral composition at or below iron has ys ≥ s, the threshold is attained, and some neutral composition lies strictly below iron. The phrase "gap of finite width" from the u,d sector is a fair way to put s > 0. The English does not claim more than `Result`.
- **Not from the wild part.** By the write-up's own converse (step 6), `Result` is equivalent to the Hypothesis in every `World`, so it is a restatement, not a consequence.
  - Property 3 is the Hypothesis's "strictly below iron" clause, copied unchanged.
  - Properties 1 and 2 come from compactness of the neutral set, continuity of `quarkE`, and the extreme value theorem. That is standard mathematics.
  - s > 0 rests on the background axiom `ud_unstable` (neutral u,d matter lies above iron), not on Bodmer–Witten.
  - So the Hypothesis only supplies a nonempty sublevel set, and everything else comes from the modelling assumptions. The value of s is not computed or bounded, so nothing physical is learned. The "threshold" is just the minimum of ys over a nonempty compact set, so the theorem says little more than "if strange matter is stable, it contains strange quarks." That is the definition of strange matter in the Farhi–Jaffe / Witten setup.
- **Known.** In the literature, the lower edge of the stability window comes from requiring two-flavour matter not to be absolutely stable. Stable matter therefore has nonzero strangeness, and the strangeness fraction is routinely computed (for example f_s ≈ 0.48 in one NJL model). Searches: "strange quark matter minimum strangeness fraction two-flavor unstable Farhi Jaffe". Sources:
  - [arXiv:1210.2350](https://arxiv.org/pdf/1210.2350): stability window; the lower limit comes from two-flavour matter not being absolutely stable.
  - [astro-ph/9809032](https://arxiv.org/pdf/astro-ph/9809032): review of the physics and astrophysics of strange quark matter.
  - [hep-ph/9810529](https://web3.arxiv.org/pdf/hep-ph/9810529): NJL-model study finding instability above a strangeness fraction of about 0.48.
  - [nucl-th/0203007](https://arxiv.org/pdf/nucl-th/0203007): a higher strangeness fraction favours stability.
  - [Fermilab 1988 review](https://lss.fnal.gov/archive/1988/pub/Pub-88-058-A.pdf): commentary on Farhi–Jaffe.
- **Verdict:** don't keep it. It is a tautological repackaging of the Hypothesis plus a background axiom.
