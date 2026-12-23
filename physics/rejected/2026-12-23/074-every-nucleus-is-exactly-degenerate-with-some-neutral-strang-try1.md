# Every nucleus is exactly degenerate with some neutral strange quark matter composition

- Hypothesis: #74 Strange matter is the true ground state ([file](../../hypotheses/074-strange-matter-is-the-true-ground-state.md), [Lean](../../formal/H074.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [074-every-nucleus-is-exactly-degenerate-with-some-neutral-strang-try1.lean](074-every-nucleus-is-exactly-degenerate-with-some-neutral-strang-try1.lean)

## Result
For every bound nucleus (Z, A) there is an electrically neutral bulk quark matter composition that contains a strictly positive amount of strangeness and whose energy per baryon is exactly equal to the energy per baryon of that nucleus. In other words, for every element in the nuclear chart, the strange quark matter energy surface crosses that element's energy level exactly.

## How it follows from the hypothesis
1. The given consequence `metastable` supplies a neutral composition G = (u1, d1, s1, e1) with s1 > 0. Its energy lies strictly below every nucleus, and every atom lies strictly below its own flavour-preserving quark composition.
2. Fix a bound nucleus (Z, A). Its atom composition P = ((A+Z)/A, (2A-Z)/A, 0, Z/A) is neutral (`atom_neutral`). Its energy is strictly above E = nucE Z A (`atom_stable`). The energy of G is strictly below E.
3. The neutral set is convex because its constraints are linear equalities and nonnegativity. So every point (1-t)P + tG with t in [0,1] is neutral (`neutral_mix`).
4. The map t ↦ quarkE((1-t)P + tG) is continuous. It is the continuous `quarkE` composed with an affine path. At t = 0 it is above E and at t = 1 it is below E. The intermediate value theorem (`intermediate_value_Icc'`) therefore gives some t in [0,1] where the energy equals E exactly.
5. That t cannot be 0, because the energy at P is strictly above E. So t > 0, and the strangeness of the crossing point is t·s1 > 0.

## Why the hypothesis is needed
Take a world where every neutral quark composition costs 940 MeV and every nucleus costs 930 MeV. All the World axioms hold there. No quark composition reaches 930 MeV, though, so no nucleus has a degenerate quark state and Result fails. Without the Bodmer–Witten claim the quark energy surface can sit entirely above the nuclear chart. The hypothesis pushes part of it below iron, and continuity then forces it to cross every nuclear level.

```lean
/-- For every bound nucleus there is a neutral, strange bulk quark matter composition with
exactly the same energy per baryon. -/
def Result (w : World) : Prop :=
  ∀ Z A, w.bound Z A → ∃ yu yd ys ye, Neutral yu yd ys ye ∧ 0 < ys ∧
    w.quarkE yu yd ys ye = w.nucE Z A
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES: **MATCH.** The English says that every bound (Z, A) has a neutral composition with ys > 0 whose quarkE equals nucE Z A. That is what `Result` says. The phrase "the energy surface crosses that element's level" is only a paraphrase and claims nothing extra.

**FROM_WILD.** The result is the intermediate value theorem applied to a modelling assumption. It barely depends on the wild part of the hypothesis.
- **Little of the hypothesis is used.** The proof needs only one fact from it: some neutral point lies below every nucleus. The claim that this point is the energy-minimising (β-equilibrium) ground state is never used. Bodmer–Witten is reduced to "the surface dips below 930 MeV somewhere." Strangeness of that point comes from the `ud_unstable` axiom, not from the hypothesis.
- **The upper endpoint is put in by hand.** `atom_stable` says quarkE at each atom's own flavour composition is above that atom's energy. With that axiom, continuity of quarkE and convexity of the neutral set, any sub-iron point gives a crossing. Remove `atom_stable` and nothing in the hypothesis supplies the other side of the IVT bracket.
- **The "degeneracy" has no physical meaning.** quarkE is a function over arbitrary off-equilibrium flavour compositions, so its level sets are continua. Saying such a surface crosses a given energy is not a statement about states that exist, and nothing about transitions or observables follows from it. A continuous surface spanning an interval hits every value inside that interval. Calling this "exact degeneracy for every element" hides how little it says.
- **The countermodel proves less than it seems.** The `notAlways` model, where everything sits at 940 MeV, only shows that Result needs some point below each nucleus. It does not show that Result depends on the ground-state content of Bodmer–Witten.

Verdict: a trivial IVT corollary built on a modelling axiom. Not worth keeping.

**NOVELTY.** I ran one search on strange quark matter energy per baryon, degeneracy with nuclei, and intermediate value framings of Bodmer–Witten. The results only cover the standard material: three-flavour E/A below about 930 MeV for absolute stability, the strange quark opening an extra Fermi sea, and the stability window depending on the model. No paper states this "every nucleus is degenerate with some strange composition" result, almost certainly because it says nothing physically.

Sources:
- [Conditions for the existence of stable strange quark matter (arXiv:1612.00755)](https://arxiv.org/pdf/1612.00755)
- [Stability of strange quark matter (hep-ph/0110091)](https://ar5iv.labs.arxiv.org/html/hep-ph/0110091)
- [Strange Quark Matter and Compact Stars (astro-ph/0407155)](https://arxiv.org/pdf/astro-ph/0407155)
- [arXiv:1210.1968](https://arxiv.org/pdf/1210.1968v1)
- [Strange stars in the Field Correlator Method (arXiv:1104.3352)](https://arxiv.org/pdf/1104.3352)
- [Prog. Theor. Phys. 89(3):657](https://academic.oup.com/ptp/article/89/3/657/1886201)
