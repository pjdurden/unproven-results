# A sharp, positive strangeness threshold for quark matter as bound as iron

- Hypothesis: #74 Strange matter is the true ground state ([file](../../hypotheses/074-strange-matter-is-the-true-ground-state.md), [Lean](../../formal/H074.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [074-a-sharp-positive-strangeness-threshold-for-quark-matter-as-b-try2.lean](074-a-sharp-positive-strangeness-threshold-for-quark-matter-as-b-try2.lean)

## Result

If the Bodmer–Witten hypothesis holds, there is a definite strangeness threshold δ > 0 with two properties:

1. Every electrically neutral bulk quark-matter composition whose energy per baryon is at or below that of ⁵⁶Fe has at least δ strange quarks per baryon.
2. The threshold is reached. Some neutral composition with exactly δ strange quarks per baryon has an energy per baryon exactly equal to iron's.

So the stable region cannot be approached by adding a tiny amount of strangeness to two-flavour matter. There is a finite gap at the bottom, and its edge sits exactly at iron's energy.

## How it follows from the hypothesis

1. Let `stab w` be the set of neutral compositions (yu, yd, ys, ye) with quarkE ≤ nucE(⁵⁶Fe). It is closed because it is cut out by continuous inequalities and equalities, using `quarkE_cont` (`stab_closed`).
2. Neutrality forces 0 ≤ yu, yd, ys ≤ 3 and 0 ≤ ye ≤ 2. So `stab w` is a closed subset of a compact box, and it is compact (`stab_compact`).
3. The hypothesis provides a neutral composition strictly below iron, so `stab w` is nonempty. This is the only step that uses the wild claim.
4. The strangeness map p ↦ ys is continuous. On the nonempty compact set it attains a minimum δ at some composition (u, v, δ, e). So every neutral composition at or below iron has ys ≥ δ.
5. δ > 0. If δ were 0, the minimiser would be neutral two-flavour matter, and `ud_unstable` puts that strictly above iron. That contradicts membership in `stab w`.
6. The minimiser's energy equals iron's exactly. Suppose instead it were strictly below. Moving a small amount t of strangeness into down quarks, (u, v+t, δ−t, e), keeps baryon number and charge fixed, so the matter stays neutral.
7. By continuity, a small enough t > 0 still gives energy below iron. That composition has strangeness δ − t < δ, which contradicts step 4. So the energy equals nucE(⁵⁶Fe).

## Why the hypothesis is needed

Without the hypothesis, no neutral quark matter has to be as bound as iron. Take quarkE ≡ 940 MeV and nucE ≡ 930 MeV. Every field of `World` holds. But no composition has energy equal to iron's, so there is no composition at the threshold and Result fails (`needs`).

Compactness, continuity and the two-flavour premise only make the threshold well defined and positive. The threshold exists only because the hypothesis supplies some neutral strange matter at least as bound as iron.

```lean
/-- Sharp strangeness threshold: a fixed positive strange fraction `δ` is needed for neutral
bulk quark matter to be as bound as ⁵⁶Fe, and at exactly `δ` some neutral composition is
degenerate with iron. -/
def Result (w : World) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧
    (∀ yu yd ys ye, Neutral yu yd ys ye → w.quarkE yu yd ys ye ≤ w.nucE 26 56 → δ ≤ ys) ∧
    ∃ yu yd ye, Neutral yu yd δ ye ∧ w.quarkE yu yd δ ye = w.nucE 26 56
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English describes `Result` correctly. Point 1 is the lower bound: every neutral composition at or below iron's energy has ys ≥ δ. Point 2 is that the bound is reached: some neutral composition with ys = δ has energy exactly equal to iron's. The sentence about a "finite gap" that "cannot be approached by adding a tiny amount of strangeness" is just a restatement of δ > 0. It adds nothing beyond `Result`.
- **FROM_WILD: NO.** The hypothesis is used in one place only. It supplies a single neutral point with energy below iron, which makes `stab w` nonempty. Its real content is never used: that the ground state is a global minimiser of quarkE, and that this minimiser has positive strangeness.
  - The rest is generic topology. `stab w` is closed and bounded, so it is compact, and ys attains a minimum on it. δ > 0 follows from `ud_unstable`, which is a modelling assumption. "Equality at δ" is a boundary or intermediate-value step: you move strangeness into down quarks and use continuity. The same argument works for any continuous function that is above a level c on the face ys = 0 and below c at some point. "Strange" and "iron" play no role in it.
  - So `Result` amounts to "some strange point below iron" plus continuity plus the two-flavour premise, which is just the hypothesis restated through the intermediate value theorem. δ depends entirely on the arbitrary function quarkE. The result gives no number, no bound and nothing testable. Physically it is weaker than the hypothesis itself, which already gives the metastability result (`metastable`). The `needs` counter-model (quarkE ≡ 940) shows only that something has to lie below iron. It does not show that the wild physics carries any weight.
  - Also, "neutral" here does not impose β-equilibrium. So the "threshold" covers compositions out of weak equilibrium, which nature would not realise as bulk ground states. The physical meaning is thin.
- **NOVELTY: KNOWN.** The usual presentations already contain this content. They plot energy per baryon against strangeness fraction, the curve sits above 930 MeV at f_s = 0 and dips below it near f_s ≈ 0.7–1 inside the stability window, and a crossing point is implicit. This goes back to Farhi–Jaffe (PRD 30, 1601, 1984) and is in Madsen's review. The abstract compactness statement is not stated anywhere as a theorem, but it is a routine consequence and not new physics.
  - One search, "strange quark matter minimum strangeness fraction for stability relative to iron Farhi Jaffe". It did not turn up the Farhi–Jaffe paper itself.
  - [Physics of Strange Matter, Madsen review, nucl-th/9801062](https://arxiv.org/pdf/nucl-th/9801062): energy minimum near f_s ≈ 0.7 for m_s = 150 MeV.
  - [hep-ph/0205251](https://www.arxiv.org/pdf/hep-ph/0205251): absolute stability means E/A below about 930 MeV.
  - [arXiv 1210.1968](https://arxiv.org/pdf/1210.1968v1): Farhi–Jaffe weak-equilibrium setup.
  - [Fermilab Conf-91-349-A](https://lss.fnal.gov/archive/1991/conf/Conf-91-349-A.pdf): stability window in the bag constant B.
  - [hep-ph/0209184](https://arxiv.org/pdf/hep-ph/0209184): model dependence of strange-matter stability.
- **Verdict: not worth keeping.** It is a formally correct topological corollary that uses the hypothesis only to provide one point below iron.
