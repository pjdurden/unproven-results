# Strange matter below iron needs a minimum strangeness, and some strange composition has exactly iron's energy

- Hypothesis: #74 Strange matter is the true ground state ([file](../../hypotheses/074-strange-matter-is-the-true-ground-state.md), [Lean](../../formal/H074.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [074-strange-matter-below-iron-needs-a-minimum-strangeness-and-so-try1.lean](074-strange-matter-below-iron-needs-a-minimum-strangeness-and-so-try1.lean)

## Result
Assume neutral bulk quark matter has a ground state below ⁵⁶Fe. Then two things follow.

1. **Minimum strangeness.** There is a strangeness fraction δ > 0 with these properties:
   - some neutral quark composition with exactly δ strange quarks per baryon has an energy per baryon at or below iron's;
   - every neutral quark composition at or below iron's energy has at least δ strange quarks per baryon.

   So no trace amount of strangeness can make quark matter stable. Below iron there is a sharp, nonzero lower limit on the strange fraction, and some composition reaches it.

2. **A composition tied with iron.** Some neutral composition with nonzero strangeness has an energy per baryon exactly equal to that of ⁵⁶Fe. The line between stable and metastable matter is crossed inside strange matter.

## How it follows from the hypothesis
1. Define `lowSet w` as the set of neutral compositions whose energy is at or below iron's. It is closed because it is cut out by six linear (in)equalities plus `quarkE ≤ E_Fe`, and `quarkE` is continuous.
2. Neutrality bounds each component: `yu, yd, ys ≤ 3`, and `3 ye = 2yu - yd - ys ≤ 6`. So `lowSet w` sits inside a closed box in ℝ⁴ and is therefore compact.
3. The hypothesis gives a ground state with energy below iron's, so `lowSet w` is nonempty.
4. The map `p ↦ ys` is continuous, so it has a minimum on the compact nonempty set `lowSet w`. Call the minimiser `(a, b, c, d)` and set δ = c. By construction this composition is at or below iron, and every other composition in `lowSet w` has `ys ≥ c`.
5. Suppose c = 0. Then `(a, b, 0, d)` is neutral two-flavour matter at or below iron's energy, which contradicts `ud_unstable`. So δ = c > 0.
6. For the tie with iron: `metastable` gives a ground state `g` with `ys > 0` and energy below iron's. The point `q = (1, 2, 0, 0)` is neutral u,d matter, so its energy is above iron's.
7. Take the straight path `(1-t)·g + t·q`. Every point on it is neutral, because the constraints are linear. Along the path, `quarkE` is continuous and goes from below `E_Fe` to above it. The intermediate value theorem then gives a `t ∈ [0,1]` where the energy equals `E_Fe`.
8. That `t` cannot be 1, because the energy at `q` is strictly above iron's. So `t < 1`, and the strange fraction `(1-t)·ys` there is positive.

## Why the hypothesis is needed
Take the world from `notAlways`: every quark composition has 940 MeV per baryon and every nucleus has 930 MeV. It satisfies all the background fields. No neutral composition is at or below iron, so the existence parts of the Result fail. The background facts alone (continuity, u,d matter above iron) give only the empty statement that whatever lies below iron is strange. The positive gap δ that is actually reached, and the composition tied with iron, both need some quark matter below iron, which only the hypothesis provides.

```lean
def Result (w : World) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧
    (∃ yu yd ye, Neutral yu yd δ ye ∧ w.quarkE yu yd δ ye ≤ w.nucE 26 56) ∧
    (∀ yu yd ys ye, Neutral yu yd ys ye → w.quarkE yu yd ys ye ≤ w.nucE 26 56 → δ ≤ ys) ∧
    (∃ yu yd ys ye, Neutral yu yd ys ye ∧ 0 < ys ∧ w.quarkE yu yd ys ye = w.nucE 26 56)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**MATCH.** The English follows Result closely: δ > 0, some composition with exactly ys = δ sits at or below iron, everything at or below iron has ys ≥ δ, and some strange composition (ys > 0) has exactly iron's energy. Two phrases go slightly beyond it. "The line between stable and metastable matter is crossed inside strange matter" is interpretation, not part of the formal statement. "No trace amount of strangeness can make quark matter stable" is a fair reading of the positive δ. Neither adds a mathematical claim, so I count it as a match.

**FROM_WILD.** The hypothesis is only used to supply one point below iron. Everything else is generic mathematics plus the modelling fields:
- **Part 1 is just a minimum on a compact set.** The set of neutral compositions at or below iron is closed and bounded, the hypothesis makes it non-empty, and the continuous map p ↦ ys has a minimum there. That minimum is positive only because of the modelling field `ud_unstable`.
- **Part 2 is the intermediate value theorem.** It runs along a straight line from the below-iron point to the u,d point (1, 2, 0, 0), which `ud_unstable` puts above iron. Any continuous function that is below a level somewhere and above it elsewhere on a convex set hits that level.
- **The physics adds nothing.** Nothing specific to strange matter (β-equilibrium, Fermi-sea arguments, m_s, the bag constant) is used. The minimiser part of the hypothesis is discarded. Swap "quark matter below iron" for any continuous function on a convex compact set that is positive on the face ys = 0 and negative somewhere, and you get the same result.
- **δ has no physical meaning.** It depends entirely on the arbitrary `quarkE` and is never estimated.

This is the "hypothesis used only trivially, as non-emptiness" case, so the answer is NO.

**NOVELTY.** It is well established that u,d quark matter is unbound while strange matter can be bound, and that energy per baryon varies continuously with strangeness fraction. Bag-model curves of E/A against f_s, with stability windows and minima near f_s ≈ 0.7–1, are textbook material (e.g. Schaffner-Bielich et al., "Physics of Strange Matter"). From those curves, a minimum strangeness for binding and a point where the energy equals iron's are immediate. I found no paper stating this exact abstract formulation, but the content is standard and implicit in the stability-window literature.

**Verdict:** not worth keeping. It is a compactness-plus-IVT exercise wearing physics labels.

Search: "strange quark matter minimum strangeness fraction stability below iron Bodmer-Witten continuity" (one standard search).

Sources:
- [Conditions for the existence of stable strange quark matter](https://arxiv.org/pdf/1612.00755)
- [arXiv 1210.1968](https://arxiv.org/pdf/1210.1968v1)
- [Physics of Strange Matter (nucl-th/9801062)](https://arxiv.org/pdf/nucl-th/9801062)
- [Physics of Strange Matter (hep-ph/9809268)](https://arxiv.org/pdf/hep-ph/9809268)
- [Properties of Strange Hadronic Matter in Bulk and in Finite Systems](https://arxiv.org/pdf/nucl-th/0005060)
- [Strange Matter: a state before black hole](https://arxiv.org/pdf/1601.05607)
- [Strangelets under strong magnetic fields](https://arxiv.org/pdf/1203.3820)
