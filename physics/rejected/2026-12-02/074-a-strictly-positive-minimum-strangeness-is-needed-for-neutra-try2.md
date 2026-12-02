# A strictly positive minimum strangeness is needed for neutral quark matter to bind at least as tightly as iron, and that minimum is reached

- Hypothesis: #74 Strange matter is the true ground state ([file](../../hypotheses/074-strange-matter-is-the-true-ground-state.md), [Lean](../../formal/H074.lean))
- Date: 2026-12-02
- Status: REJECTED
- Lean: [074-a-strictly-positive-minimum-strangeness-is-needed-for-neutra-try2.lean](074-a-strictly-positive-minimum-strangeness-is-needed-for-neutra-try2.lean)

## Result
Assume the Bodmer–Witten hypothesis. Then there is a number η > 0 with two properties:

* Some electrically neutral bulk quark matter composition has exactly η strange quarks per baryon, and its energy per baryon is at or below that of ⁵⁶Fe.
* Every neutral composition whose energy per baryon is at or below that of ⁵⁶Fe has at least η strange quarks per baryon.

So matter that binds at least as well as iron cannot be reached by adding a small amount of strangeness to two-flavour matter. The minimum strangeness is a sharp threshold that is actually attained, and it is strictly positive.

## How it follows from the hypothesis
1. `belowIron w` is the set of neutral compositions (yu, yd, ys, ye) in ℝ⁴ whose energy per baryon is at or below ⁵⁶Fe. It is closed. Each neutrality condition is a closed inequality or equation, and the energy condition is closed because `quarkE` is continuous (`belowIron_closed`).
2. Neutrality forces every coordinate into [0, 3]. The bound on ye comes from 3ye = 2yu − yd − ys ≤ 6. So `belowIron w` lies inside a compact box (`belowIron_sub`), and therefore it is compact (`belowIron_compact`).
3. The hypothesis gives a neutral composition strictly below iron. So `belowIron w` is not empty. This is the only place where the wild claim enters.
4. Strangeness per baryon is a continuous function on a nonempty compact set, so it reaches a minimum at some composition q. Call that minimum η = q_s.
5. η is positive. Neutrality gives η ≥ 0. If η were 0, then q would be neutral two-flavour matter at or below iron. That contradicts `ud_unstable`, which says such matter lies strictly above iron.
6. q itself shows the threshold is reached. Minimality on `belowIron w` shows every composition at or below iron has strangeness at least η.

## Why the hypothesis is needed
Take the world from `notAlways`: every quark composition has 940 MeV per baryon and every nucleus has 930 MeV. No neutral composition is at or below iron, so no threshold composition exists and `Result` fails (`needs`). Without the wild claim, the set of quark matter at or below iron can be empty, and then no minimum strangeness exists. The hypothesis makes that set nonempty. Compactness then turns `ud_unstable`, which only rules out exactly zero strangeness, into a uniform positive lower bound.

```lean
/-- Absolute stability needs a strictly positive minimum strangeness, and that minimum is reached:
some neutral composition with strangeness `η` is at or below ⁵⁶Fe, and every neutral composition
at or below ⁵⁶Fe has strangeness at least `η`. -/
def Result (w : World) : Prop :=
  ∃ η : ℝ, 0 < η ∧
    (∃ yu yd ys ye, Neutral yu yd ys ye ∧ ys = η ∧ w.quarkE yu yd ys ye ≤ w.nucE 26 56) ∧
    (∀ yu yd ys ye, Neutral yu yd ys ye → w.quarkE yu yd ys ye ≤ w.nucE 26 56 → η ≤ ys)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English matches `Result`: there is an η > 0 that some neutral composition at or below ⁵⁶Fe reaches, and every neutral composition at or below ⁵⁶Fe has strangeness ≥ η. The line about "cannot be reached by adding a small amount of strangeness" is a fair reading of the bound, not an extra claim.
- **From the wild claim.** No. Once you have the background assumptions (continuous `quarkE`, neutrality confining compositions to a compact box, and `ud_unstable`), the Result is the extreme value theorem plus one nonemptiness premise. The wild hypothesis is used only to make `belowIron` nonempty: "there exists a composition below iron." Its minimality clause is never used.
  - **First conjunct:** it is the hypothesis's own witness, weakened from < to ≤. The `metastable` theorem already gets ys > 0 for it from `ud_unstable` in two lines.
  - **What is new:** only that the minimum is attained. That comes from compactness of a closed, bounded set in ℝ⁴ and has nothing to do with physics. The positivity of η comes from `ud_unstable`, a background assumption, not from the wild claim.
  - **The `notAlways` argument:** it only shows that nonemptiness needs *some* premise. Any premise saying "something is at or below iron" would do, so the wild content is used in a trivial way.
  - **Physical meaning:** the threshold says nothing quantitative (no value or bound for η). Because `quarkE` is continuous and two-flavour matter sits strictly above iron, a positive gap is automatic.
- **Novelty.** As physics, this is standard background. The "stability window" literature already says two-flavour matter is unbound, three-flavour matter is bound for B^{1/4} ≲ 163 MeV, and the strangeness fraction sits at a finite value (≈0.7 for m_s = 150 MeV). A minimum is implicit in that picture. Nobody has published this exact abstract theorem, but only because it is a routine compactness exercise. Not worth keeping.
- **Search:** "strange quark matter stability minimum strangeness fraction required to be bound below iron" (standard mode).
- **Sources:**
  - [Dense matter in compact stars, arXiv:1001.3294](https://arxiv.org/pdf/1001.3294)
  - [Physics of Strange Matter, nucl-th/9801062](https://arxiv.org/pdf/nucl-th/9801062)
  - [Conditions for the existence of stable SQM, arXiv:1612.00755](https://arxiv.org/pdf/1612.00755)
  - [SQM with effective quark masses, hep-ph/9701335](https://arxiv.org/pdf/hep-ph/9701335)
  - [Stability of SQM: model dependence, hep-ph/0209184](https://arxiv.org/pdf/hep-ph/0209184)
  - [arXiv:1210.1968](https://arxiv.org/pdf/1210.1968v1)
  - [astro-ph/9708092](https://arxiv.org/pdf/astro-ph/9708092)
