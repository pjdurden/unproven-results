# A large strangelet can absorb any nucleus using only strong interactions and stay below that nucleus in energy

- Hypothesis: #74 Strange matter is the true ground state ([file](../../hypotheses/074-strange-matter-is-the-true-ground-state.md), [Lean](../../formal/H074.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [074-a-large-strangelet-can-absorb-any-nucleus-using-only-strong-try3.lean](074-a-large-strangelet-can-absorb-any-nucleus-using-only-strong-try3.lean)

## Result
Suppose the hypothesis holds. Then there is a neutral bulk composition `G = (yu, yd, ys, ye)` with strictly positive strangeness, and a dilution threshold `t0 > 0` that is the same for every nucleus, with the following property.

Take any existing nucleus `(Z, A)`. Mix its neutral atom into a lump of `G` matter so that the atom supplies a baryon fraction `t` with `0 ≤ t ≤ t0`. Use strong interactions only, so each flavour is conserved. The mixed composition is then `(1-t)·G + t·(atom flavours)`. Its energy per baryon satisfies

  quarkE(G) ≤ E(mixture) < nucE(Z, A).

So the material absorbed by a large enough strangelet is deconfined at once, with an energy gain and with no weak decay. The isolated atom cannot do this, because the World assumes `atom_stable`: its own flavour-preserving quark state lies above it. The left inequality says the absorbed lump is not yet at the bottom. Later weak (flavour-changing) decays can only lower it further, towards `quarkE(G)`. One threshold `t0` works for every nucleus in the periodic table at once.

## How it follows from the hypothesis
1. The hypothesis gives a neutral composition `G` that minimises quarkE over all neutral compositions and has `quarkE(G) < nucE(Fe)`. If `ys = 0`, then `ud_unstable` would put `G` above iron. Hence `ys > 0`.
2. quarkE is continuous, so the set `{p : quarkE p < nucE(Fe)}` is open in ℝ⁴. It contains `G`, so it contains a ball of radius `ε > 0` around `G` (sup metric).
3. Every coordinate of a neutral composition lies in `[0, 3]` (lemma `Neutral.bounds`; `ye ≤ 2` follows from `3 ye = 2 yu - yd - ys`). So each coordinate of `(1-t)G + t x - G = t(x - G)` has size at most `3t` (lemma `comp_close`). Choosing `t0 = min(ε/6, 1)` puts every mixture with `t ≤ t0` inside the ball, for every neutral `x` at once (lemma `mix_dist`).
4. An atom's flavour content is neutral (`atom_neutral`). Neutrality is a set of linear constraints plus sign conditions, so a convex combination of neutral compositions is neutral (lemma `mix_neutral`).
5. Upper bound: by step 3 the mixture lies below `nucE(Fe)`, and `fe_min` gives `nucE(Fe) ≤ nucE(Z, A)`.
6. Lower bound: by step 4 the mixture is neutral, so the global minimality of `G` from the hypothesis gives `quarkE(G) ≤ E(mixture)`.

## Why the hypothesis is needed
The proof uses the hypothesis in three ways: the point below iron (step 2), the positive strangeness via `ud_unstable` (step 1), and global minimality (step 6). Without the hypothesis the result can fail. Take the World in which all quark matter costs 940 MeV per baryon and every nucleus costs 930 MeV. This World meets every background axiom. At `t = 0` with iron, the result would require `940 < 930`, so it fails. The proof of `needs` uses exactly this World.

```lean
/-- Energy per baryon of a lump of composition `(yu, yd, ys, ye)` after it has absorbed, with
strong interactions only (flavour conserved), a neutral atom `(Z, A)` that makes up baryon
fraction `t` of the total. The atom brings no strange quarks. -/
def absorbE (w : World) (yu yd ys ye : ℝ) (Z A : ℕ) (t : ℝ) : ℝ :=
  w.quarkE ((1 - t) * yu + t * (((A:ℝ) + Z) / A)) ((1 - t) * yd + t * ((2 * (A:ℝ) - Z) / A))
    ((1 - t) * ys + t * 0) ((1 - t) * ye + t * ((Z:ℝ) / A))

/-- Strangelet swallowing: there is a neutral strange composition and one dilution threshold
`t0 > 0` such that, for every existing nucleus, absorbing it with strong interactions only
(baryon fraction at most `t0`) gives matter below that nucleus per baryon, but not below the
lump's own energy. -/
def Result (w : World) : Prop :=
  ∃ yu yd ys ye, Neutral yu yd ys ye ∧ 0 < ys ∧ ∃ t0 : ℝ, 0 < t0 ∧
    ∀ Z A, w.bound Z A → ∀ t, 0 ≤ t → t ≤ t0 →
      w.quarkE yu yd ys ye ≤ absorbE w yu yd ys ye Z A t ∧
      absorbE w yu yd ys ye Z A t < w.nucE Z A
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
**MATCH.** The English goes beyond what Result says in three places:
- **"With an energy gain."** Result only shows E(mix) < nucE(Z,A). Absorption releases energy only if E(mix) < (1−t)·quarkE(G) + t·nucE(Z,A). That is a stricter bound, because quarkE(G) < nucE. So Result does not show that absorption is exothermic, which is the whole physical point of "swallowing". The headline compares against the wrong energy.
- **"Not yet at the bottom."** The left inequality is ≤, not <, and it holds with equality at t = 0. So nothing here says the lump sits above G.
- **"Later weak decays can only lower it further, towards quarkE(G)."** Result contains no dynamics or weak-decay statement at all.

Two smaller gaps: "Large enough strangelet" maps only loosely onto a fixed fraction t ≤ t0, since Result sets no size or finite-A scale and works in the bulk limit with no Coulomb barrier. "Deconfined at once" is an interpretation, not something Result states.

**FROM_WILD.** This is a near-restatement plus an epsilon argument. Hypothesis already gives a neutral point G below Fe that minimises the energy globally. The lower bound in Result is just that minimality, applied to a mixture that is neutral by linearity. The upper bound only says that, by continuity, points near G also lie below Fe, and fe_min then extends this to every nucleus. ys > 0 comes from the modelling axiom ud_unstable, not from new physics. The uniform t0 holds only because neutral compositions are confined to a bounded set. That is plain topology, and nothing about strange matter is learned. The hypothesis is needed, but only as an input: existence plus continuity. The actual physics questions are left out by construction: the Coulomb barrier to fusion, surface and finite-size terms, and whether absorption is exothermic. The barrier is the main reason the literature gives for why a strangelet would not swallow nuclei.

**NOVELTY.** A stable strangelet absorbing ordinary nuclei and converting them is the textbook consequence of the Bodmer–Witten hypothesis. It goes back to Farhi & Jaffe (1984) and is the "accretion" scenario the RHIC disaster-scenario review discussed explicitly. That review notes the positively charged strangelet is repelled by nuclei, which blocks absorption. This formalization removes exactly that obstacle.

**Verdict:** not worth keeping.

Search: "strangelet absorbs ordinary nuclei converts matter Farhi Jaffe 1984 RHIC safety review…"
- [Busza, Jaffe, Sandweiss, Wilczek, Review of Speculative "Disaster Scenarios" at RHIC (hep-ph/9910333)](https://arxiv.org/abs/hep-ph/9910333)
- [ar5iv version](https://ar5iv.labs.arxiv.org/html/hep-ph/9910333)
- [BNL RHIC report](https://www.bnl.gov:443/RHIC/files/pdf/rhicreport.pdf)
- [Review of the Safety of LHC Collisions (0806.3414)](https://arxiv.org/pdf/0806.3414)
- [Agencies and Science-Experiment Risk (1610.08322)](https://arxiv.org/pdf/1610.08322)
