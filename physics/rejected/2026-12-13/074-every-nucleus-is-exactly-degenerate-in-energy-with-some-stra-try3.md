# Every nucleus is exactly degenerate in energy with some strange quark matter

- Hypothesis: #74 Strange matter is the true ground state ([file](../../hypotheses/074-strange-matter-is-the-true-ground-state.md), [Lean](../../formal/H074.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [074-every-nucleus-is-exactly-degenerate-in-energy-with-some-stra-try3.lean](074-every-nucleus-is-exactly-degenerate-in-energy-with-some-stra-try3.lean)

## Result
Assume the hypothesis. Take any bound nucleus (Z, A), including ⁵⁶Fe and the heaviest nuclei. Then some electrically neutral bulk quark matter composition with a nonzero strange quark content has exactly the same energy per baryon as that nucleus.

So the energy of neutral quark matter, as a function of composition, must cross every nuclear energy level. Each nucleus has a composition with strange quarks that is exactly degenerate with it. This degenerate composition is the threshold that a weak flavour-changing conversion must pass through.

## How it follows from the hypothesis
1. **Ground state.** From the hypothesis and `metastable`, there is a neutral composition g = (gu, gd, gs, ge) with gs > 0 and energy per baryon strictly below every bound nucleus.
2. **Starting point.** Fix a bound nucleus (Z, A). By `bound_valid` and `atom_neutral`, its flavour content a = ((A+Z)/A, (2A−Z)/A, 0, Z/A) is a neutral composition. By `atom_stable`, the quark energy at a is strictly above `nucE Z A`.
3. **Mixing stays neutral** (`Neutral.mix`). The neutral compositions form a convex set. For t in [0,1], the point (1−t)a + t g is neutral. Nonnegativity holds term by term, and both linear constraints are kept by `linear_combination`.
4. **The path is continuous.** The map t ↦ (1−t)a + t g into ℝ⁴ is continuous. Composing it with `quarkE_cont` makes F(t) = quarkE((1−t)a + t g) continuous on [0,1].
5. **Intermediate value theorem.** F(0) > nucE Z A > F(1). So `intermediate_value_Icc'` gives some t in [0,1] with F(t) = nucE Z A.
6. **The crossing has strange quarks.** t = 0 is impossible because F(0) is strictly above the nuclear energy, so t > 0. The strange content of the crossing point is (1−t)·0 + t·gs = t·gs, which is positive because gs > 0 (from step 1).

## Why the hypothesis is needed
Without the hypothesis, the energy of neutral quark matter can stay strictly above every nucleus for all compositions, strange or not. The world used in `needs` shows this: every nucleus has 930 MeV and every quark composition has 940 MeV. All the background facts hold there (iron minimal, two-flavour matter above iron, atoms stable against strong deconfinement), but no quark composition is degenerate with ⁵⁶Fe, so the Result fails. What forces a degeneracy is the strange composition below iron that the hypothesis supplies, together with the strong-interaction stability of every atom from the other side.

```lean
/-- For every bound nucleus there is a neutral bulk quark composition, containing strange
quarks, whose energy per baryon equals that of the nucleus exactly. -/
def Result (w : World) : Prop :=
  ∀ Z A, w.bound Z A → ∃ yu yd ys ye, Neutral yu yd ys ye ∧ 0 < ys ∧
    w.quarkE yu yd ys ye = w.nucE Z A
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **MATCH.** The headline sentence, "every nucleus is exactly degenerate with some strange quark matter composition", matches `Result`. The English then claims more than `Result` does. It says the degenerate composition "is the threshold that a weak flavour-changing conversion must pass through", and that quark energy "must cross every nuclear energy level". `Result` only asserts that a point exists on a straight line in composition space where an arbitrary continuous function takes a given value. That line is not a physical conversion path, and nothing in `Result` makes the point a threshold, a barrier, or a dynamical intermediate. Calling it "exactly degenerate" also hides the fact that the point is generically far off β-equilibrium and has no physical meaning. The physics reading is not supported, so the answer is NO.
- **FROM_WILD.** The hypothesis is not literally decorative, since the `notAlways`/`needs` world shows that `Result` can fail without it. But the hypothesis contributes only one thing: some neutral composition with ys > 0 lies below iron. That is already `metastable`, which is nearly a restatement of the hypothesis. The minimiser part and the β-equilibrium content are never used. Everything else comes from known mathematics and the modelling assumptions:
  - the intermediate value theorem on a convex set;
  - the assumed global continuity of `quarkE` over the composition space;
  - the assumed `atom_stable` axiom, which supplies the "above" endpoint.

  So `Result` is "metastable + IVT". It is a trivial corollary and says nothing new about strange matter. Existence of a level crossing for a continuous function between a point above and a point below a value is pure mathematics, and the physics content is a modelling artefact. The answer is NO.
- **NOVELTY.** I ran one search, for strange quark matter energy per baryon degenerate with a nucleus at an intermediate strangeness fraction, as a weak-conversion threshold. It found standard material on energy per baryon versus strangeness fraction and on the stability window relative to ⁵⁶Fe. Nothing states this "degeneracy" as a result, most likely because it is a trivial IVT observation rather than a physics claim. Examples: [hep-ph/0110091](https://arxiv.org/abs/hep-ph/0110091), [hep-ph/0209184](https://arxiv.org/abs/hep-ph/0209184), [hep-ph/0402234](https://arxiv.org/pdf/hep-ph/0402234), [nucl-th/9801062](https://arxiv.org/pdf/nucl-th/9801062), [1210.1968](https://arxiv.org/pdf/1210.1968v1). Not found, but not worth keeping.
- **Verdict.** Reject. The result is correctly proved, but it is physically empty, and the English presents an IVT artefact as a conversion threshold.
