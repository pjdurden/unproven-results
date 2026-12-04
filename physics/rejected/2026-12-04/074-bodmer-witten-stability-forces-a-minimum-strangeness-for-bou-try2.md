# Bodmer–Witten stability forces a minimum strangeness for bound quark matter

- Hypothesis: #74 Strange matter is the true ground state ([file](../../hypotheses/074-strange-matter-is-the-true-ground-state.md), [Lean](../../formal/H074.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [074-bodmer-witten-stability-forces-a-minimum-strangeness-for-bou-try2.lean](074-bodmer-witten-stability-forces-a-minimum-strangeness-for-bou-try2.lean)

## Result

Assume neutral bulk quark matter (with strange quarks allowed) has a composition lighter than ⁵⁶Fe. Then there is a critical strangeness fraction s* > 0 with two properties:

- **Gap:** any neutral composition at or below the iron energy per baryon has at least s* strange quarks per baryon. Every composition with fewer than s* strange quarks per baryon is strictly heavier than iron, including compositions with only a trace of strangeness.
- **The threshold is reached:** some neutral composition has exactly s* strange quarks per baryon and energy at or below iron.

So the matter that is bound relative to iron sits at a finite distance from the strangeness-free face of the composition space. Small amounts of strangeness never bring u,d matter below iron. This is a quantitative statement. It is not just the fact that the ground state contains strangeness. It rules out a sequence of bound compositions whose strangeness tends to zero.

## How it follows from the hypothesis

1. The neutral compositions form a closed subset of ℝ⁴, because they are cut out by non-strict inequalities and linear equations (`neutralSet_isClosed`).
2. Every neutral composition lies in the box [0,3]⁴: the sum rule bounds yu, yd and ys, and the charge equation gives ye ≤ 2. So the neutral set is compact (`neutralSet_subset`, `neutralSet_isCompact`).
3. Let S be the neutral compositions with quarkE ≤ E(⁵⁶Fe). quarkE is continuous, so S is closed in a compact set and is therefore compact.
4. The hypothesis supplies a neutral composition with quarkE < E(⁵⁶Fe), so S is nonempty. This is where the wild claim enters.
5. The strangeness coordinate p ↦ ys is continuous, so it attains a minimum s* on S at some composition x. That gives both the attained threshold and the gap.
6. s* > 0: if s* = 0, then x is neutral two-flavour matter, and `ud_unstable` puts it strictly above iron. That contradicts x ∈ S.

## Why the hypothesis is needed

Without the Bodmer–Witten claim, nothing need lie at or below iron. In the world from `notAlways` every neutral composition has 940 MeV per baryon, against 930 for iron. That world satisfies every `World` axiom, but no composition reaches the threshold, so the "threshold is reached" clause of `Result` fails (`needs`). The gap and its positivity only mean something once the hypothesis makes the bound set S nonempty. Compactness then turns `ud_unstable` (which only covers the face ys = 0) into a uniform lower bound on strangeness.

```lean
/-- Neutral compositions as a subset of ℝ⁴ (coordinates `yu, yd, ys, ye`). -/
def neutralSet : Set (ℝ × ℝ × ℝ × ℝ) := {p | Neutral p.1 p.2.1 p.2.2.1 p.2.2.2}

/-- There is a critical strangeness per baryon `smin > 0`: every neutral quark-matter
composition at or below the energy per baryon of ⁵⁶Fe carries at least `smin` strange quarks
per baryon, and this threshold is attained by a composition at or below iron. -/
def Result (w : World) : Prop :=
  ∃ smin : ℝ, 0 < smin ∧
    (∀ yu yd ys ye, Neutral yu yd ys ye → w.quarkE yu yd ys ye ≤ w.nucE 26 56 → smin ≤ ys) ∧
    (∃ yu yd ye, Neutral yu yd smin ye ∧ w.quarkE yu yd smin ye ≤ w.nucE 26 56)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English text says what `Result` says. The first clause gives the "gap": any neutral composition at or below iron has at least s* strangeness. Its contrapositive is the English "below s* means strictly heavier than iron". The second clause says the threshold is attained. "No sequence of bound compositions has strangeness tending to zero" follows immediately. The English does not overclaim about the size of s*. But calling the result "quantitative" is misleading: it gives no bound or estimate for s*, only that some positive number exists.
- **FROM_WILD.** The Bodmer–Witten hypothesis is used only to make the set S = {neutral compositions with quarkE ≤ E(⁵⁶Fe)} nonempty. Even then only its weakest part is used: that some composition lies below iron. The claim that it is the energy minimum is never used. The real content is a standard topology fact. A continuous function (strangeness ys) on a nonempty compact set has a minimum. That minimum is positive because the modelling axiom `ud_unstable` puts the ys = 0 face strictly above iron. Put simply: if quarkE is continuous and lies above iron on a closed face, then above-iron extends to a uniform neighbourhood of that face. This comes from the `World` axioms (`quarkE_cont`, `ud_unstable`) plus compactness, not from the wild claim. Without the hypothesis, the gap clause holds vacuously. The attained clause just restates "S is nonempty", which is a weakened form of the hypothesis. So the hypothesis is used decoratively, only to supply a witness. The result is also weaker in physical content than the already proved `metastable`, which says the ground state has ys > 0. The only addition is a compactness wrapper.
- **NOVELTY.** The physics is standard. Farhi–Jaffe (1984) is the original bag-model analysis of when strange quark matter is stable. In it, two-flavour matter is unbound while strange matter can be bound, and stability depends on the strangeness content, set by β-equilibrium and m_s. Later work on strangelets studies how stability depends on the strangeness fraction. The abstract claim "there is a positive minimum strangeness for anything bound" is an obvious corollary, and nothing about it is new.
- **Searches.** "strange quark matter minimum strangeness fraction stability window Farhi Jaffe strangelet".
- **Verdict.** Not worth keeping. It is a compactness corollary of the modelling axioms, the wild hypothesis only supplies a witness, and it says nothing quantitative about s*.

Sources:
- [Stability of color-flavor locked strangelets](https://arxiv.org/pdf/hep-ph/0401075)
- [arXiv 1210.1968](https://arxiv.org/pdf/1210.1968v1)
- [Strangelets in Cosmic Rays](https://ar5iv.labs.arxiv.org/html/astro-ph/0612784)
- [Strangelets ,  Effects of Finite Size and Exact Color Singletness](https://arxiv.org/pdf/1904.04534)
- [Fermilab Conf-91-349-A](https://lss.fnal.gov/archive/1991/conf/Conf-91-349-A.pdf)
