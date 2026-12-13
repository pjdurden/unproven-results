# Strange matter below every nucleus is stable across a whole band of strangeness at fixed charge

- Hypothesis: #74 Strange matter is the true ground state ([file](../../hypotheses/074-strange-matter-is-the-true-ground-state.md), [Lean](../../formal/H074.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [074-strange-matter-below-every-nucleus-is-stable-across-a-whole-try2.lean](074-strange-matter-below-every-nucleus-is-stable-across-a-whole-try2.lean)

## Result
Take neutral bulk quark matter. Swapping a down quark for a strange quark (the nonleptonic weak process u d → u s) leaves the electric charge unchanged, so it also leaves the electron content unchanged. If strange matter is the true ground state, there is a fixed up-quark content yu, a fixed electron content ye, and an interval of strangeness a ≤ ys ≤ b with 0 < a < b with this property: every composition (yu, 3 − yu − ys, ys, ye) with ys in the interval is electrically neutral and has lower energy per baryon than every nucleus. So stability below iron is not tied to one fine-tuned strangeness fraction. A whole family of compositions, linked to each other by charge-neutral d ↔ s weak conversions, sits below all of nuclear matter. Every member of the family has strictly positive strangeness, and the result is in fact equivalent to the hypothesis (see `reverse`).

## How it follows from the hypothesis
1. The proven consequence `metastable` gives a neutral composition (yu, yd, ys, ye) with ys > 0 whose energy is below every bound nucleus. In particular it is below ⁵⁶Fe.
2. Neutrality forces yd = 3 − yu − ys and ye = yu − 1. These come from the two linear constraints, so the composition is fixed by yu and ys alone.
3. Hold yu fixed and vary ys = s. Then g(s) = quarkE(yu, 3 − yu − s, s, yu − 1) is a continuous function of s, because `quarkE_cont` is composed with a continuous map ℝ → ℝ⁴.
4. The set {s : g(s) < E(⁵⁶Fe)} is open and contains ys. So it contains a ball of radius ε > 0 around ys.
5. Set a = max(ys − ε/2, ys/2) and b = ys. Then 0 < a < b because ys > 0, and [a, b] lies inside the ball.
6. For each s in [a, b], the composition (yu, 3 − yu − s, s, yu − 1) is neutral. The down content stays nonnegative because s ≤ ys, s > 0, and the charge balance holds identically. Its energy is below iron by step 4, and so below every nucleus by `fe_min`.
7. Converse (`reverse`): the set of neutral compositions is closed and lies inside the box [0,3]⁴, so it is compact. A continuous `quarkE` therefore has a minimiser on it. That minimiser lies at or below the point at s = a, which is below iron. This gives back the Hypothesis.

## Why the hypothesis is needed
Without the hypothesis, `ud_unstable` and `atom_stable` allow every neutral composition to lie above iron. An example is the world in `notAlways`, where quark matter sits at 940 MeV and every nucleus at 930 MeV. In such a world no strange composition at all lies below iron, so no band can exist. `needs` is proved by sending that world through `reverse`: Result would imply the Hypothesis, and the Hypothesis fails there. Because `reverse` holds, Result is exactly as strong as the Bodmer–Witten claim. It holds in a world precisely when strange matter is the true ground state.

```lean
def Result (w : World) : Prop :=
  ∃ yu ye a b : ℝ, 0 < a ∧ a < b ∧ ∀ s ∈ Set.Icc a b,
    Neutral yu (3 - yu - s) s ye ∧
    ∀ Z A, w.bound Z A → w.quarkE yu (3 - yu - s) s ye < w.nucE Z A
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH (overclaim):** The title says strange matter "is stable across a whole band of strangeness." Result only says each composition in the band has lower energy per baryon than every bound nucleus. It does not say these compositions are stable against each other, against weak decay or against hadronic channels. They are not minimisers, so they are not ground states. Calling them "stable" in the sense the hypothesis uses goes beyond what Result says. The phrase "linked to each other by charge-neutral d↔s weak conversions" adds physics that Result does not contain. It only notes that ye = yu − 1 is the same for every s. A minor point: the English presents ye as an independent fixed parameter, but neutrality forces ye = yu − 1. The body text admits this.
- **FROM_WILD (no):** Result is the hypothesis plus one fact: under a continuous function, the preimage of an open set is open. All the hypothesis contributes is "some neutral composition with ys > 0 lies below ⁵⁶Fe." The "band" then comes entirely from the modelling assumption `quarkE_cont` that the authors put into `World`. It is not physics that follows from the Bodmer–Witten claim. The authors' own `reverse` makes Result logically equivalent to Hypothesis, using compactness of the neutral simplex and existence of a minimiser. So Result is a restatement of the hypothesis in different words, not a consequence of it. "Not fine-tuned" is an artefact of assuming continuity. Any continuous energy functional with one point below a threshold has a neighbourhood below it. Nothing about strange quark matter is used beyond ys > 0, which `metastable` already gives trivially from `ud_unstable`.
- **NOVELTY (known):** Standard treatments plot E/A against strangeness fraction (MIT bag, CDM, FCM models) and show a broad minimum near f_s ≈ 0.7 for m_s ≈ 150 MeV. In absolutely stable parameter sets, E/A stays below 930 MeV over a finite range of f_s. So a "band of strangeness below iron" is textbook material whenever the hypothesis holds. Search used: "strange quark matter energy per baryon as function of strangeness fraction below iron range of compositions stability window." Relevant sources:
  - [Alberico & Ratti, hep-ph/0110091](https://arxiv.org/abs/hep-ph/0110091) ([PDF](https://arxiv.org/pdf/hep-ph/0110091)): minimum E/A as a function of strangeness fraction.
  - [hep-ph/0209184](https://arxiv.org/abs/hep-ph/0209184)
  - [Physics of Strange Matter, nucl-th/9801062](https://arxiv.org/pdf/nucl-th/9801062)
  - [arXiv:1210.1968](https://arxiv.org/pdf/1210.1968v1): Field Correlator Method stability window.
  - [arXiv:2503.11515](https://arxiv.org/pdf/2503.11515)
  - [arXiv:2601.11106](https://arxiv.org/pdf/2601.11106)
  - [FNAL Conf-91-349-A](https://lss.fnal.gov/archive/1991/conf/Conf-91-349-A.pdf)
  - [hep-ph/0205251](https://www.arxiv.org/pdf/hep-ph/0205251)
- **Verdict:** Not worth keeping. It is a topological triviality dressed as physics, and by the authors' own admission it is equivalent to the hypothesis.
