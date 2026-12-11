# Strange quark matter exactly matches the energy of every nucleus, and of every level from iron up to it

- Hypothesis: #74 Strange matter is the true ground state ([file](../../hypotheses/074-strange-matter-is-the-true-ground-state.md), [Lean](../../formal/H074.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [074-strange-quark-matter-exactly-matches-the-energy-of-every-nuc-try2.lean](074-strange-quark-matter-exactly-matches-the-energy-of-every-nuc-try2.lean)

## Result
Take any bound nucleus (Z, A) and any energy E between the energy per baryon of ⁵⁶Fe and that of (Z, A). Then some electrically neutral bulk quark-matter composition contains strange quarks (ys > 0) and has energy per baryon exactly E.

So the energies of neutral strange quark matter cover the whole band of nuclear binding energies, from iron up to the nucleus in question. In particular, every nucleus has exactly the same energy per baryon as some neutral strange-matter composition.

## How it follows from the hypothesis
1. **Mixing stays neutral (`neutral_mix`).** Neutral compositions form a convex set: if you mix two neutral compositions in proportions (1−t) and t, with t in [0,1], the result is neutral too. This works because neutrality is a set of linear equalities plus sign conditions.
2. **A strange state below every nucleus.** From the hypothesis, the proven consequence `metastable` gives a neutral composition g with ys > 0 whose energy is below every bound nucleus. In particular it is below ⁵⁶Fe, so its energy is at most E.
3. **The atom's own composition sits above the nucleus.** The nucleus (Z, A) has a non-strange neutral composition a (`atom_neutral`). By `atom_stable`, its quark-matter energy is strictly above nucE Z A, so it is strictly above E.
4. **Energy along the mixing line.** Define t ↦ quarkE((1−t)g + t·a). This is continuous because `quarkE_cont` is composed with an affine map.
5. **Intermediate value theorem.** The function is at most E at t = 0 and strictly above E at t = 1. So there is a t in [0,1] where it equals E exactly (`intermediate_value_Icc`).
6. **The matching point is strange.** t = 1 is ruled out, because the energy there is strictly above E. So t < 1, and the strangeness at that point is (1−t)·ys_g > 0. By step 1, the composition is neutral.

## Why the hypothesis is needed
The background axioms alone allow a world in which every neutral quark-matter composition, strange or not, has energy 940 MeV while every nucleus has 930 MeV. That world satisfies all the axioms of `World`. But no composition reaches 930 MeV, so no nucleus is matched and `Result` fails (`needs`).

Only the hypothesis supplies a strange state below iron. Together with the flavour-preserving stability of atoms, that state is what traps every nuclear energy level between two quark-matter energies.

The converse does not hold. `Result` only says some strange matter reaches iron's energy exactly. It does not say any strange matter lies strictly below iron. So `Result` is strictly weaker than the hypothesis, not a rephrasing of it.

```lean
/-- The neutral strange-quark-matter energies cover the whole nuclear band: for every bound
nucleus `(Z, A)` and every energy `E` from the ⁵⁶Fe value up to `nucE Z A`, some neutral
composition with strange quarks has energy per baryon exactly `E`. -/
def Result (w : World) : Prop :=
  ∀ Z A, w.bound Z A → ∀ E : ℝ, w.nucE 26 56 ≤ E → E ≤ w.nucE Z A →
    ∃ yu yd ys ye, Neutral yu yd ys ye ∧ 0 < ys ∧ w.quarkE yu yd ys ye = E
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **Match.** The English matches `Result`. It covers every bound nucleus (Z, A) and every E from nucE(⁵⁶Fe) up to nucE(Z, A), including E = nucE(Z, A) itself. For each such E it claims a neutral composition with ys > 0 and quarkE exactly E. It does not overclaim.
- **Why FROM_WILD is NO:**
  - **What the proof actually uses from the hypothesis.** It never uses minimality (the ground-state part), and it doesn't need "strictly below iron" either. All it uses is that some neutral strange composition has energy ≤ nucE(Fe). The rest comes from the model's setup, not from physics:
    - `quarkE` is assumed continuous on all of ℝ⁴.
    - Mixing two neutral compositions keeps the result neutral, because the neutrality conditions are linear.
    - `atom_stable` puts a point above E.
  - **It's just the intermediate value theorem.** One point is at or below E, another is strictly above, and the function between them is continuous, so it hits E. That is a standard result from analysis.
  - **It's a weakened restatement.** "Some strange matter sits at or below iron", run through the intermediate value theorem, is the hypothesis's existence claim with less in it.
  - **It has no physical content.** The matching compositions are arbitrary mixtures that are not in β-equilibrium, i.e. not equilibrium states. Matching energy per baryon with such a mixture does not mean a nucleus can convert into it, decay to it, or coexist with it. Saying "every nucleus has exactly the same energy as some strange matter" is a numerical coincidence created by the model, not a prediction.
  - **The reverse direction doesn't help.** The note that `Result` does not imply the hypothesis only shows the result is weaker, not that it is interesting.
- **Novelty search.** One standard search, for strange quark matter energy per baryon versus nuclear binding energy, continuous composition and intermediate values. Nothing in the results states this level-matching claim. The hits are standard Bodmer–Witten reviews: they cover the ⁵⁶Fe benchmark at about 930 MeV and the bag-constant window for stability, but not this result. It is probably unpublished because it is trivial, not because it is new.
- **Verdict:** don't keep it.

Sources:
- [Strange Quark Matter and Compact Stars (astro-ph/0407155)](https://arxiv.org/pdf/astro-ph/0407155)
- [Physics and Astrophysics of Strange Quark Matter (astro-ph/9809032)](https://arxiv.org/pdf/astro-ph/9809032)
- [Dense matter in compact stars (1001.3294)](https://arxiv.org/pdf/1001.3294)
- [NJL-model analysis of dense quark matter (hep-ph/0402234)](https://arxiv.org/pdf/hep-ph/0402234)
- [Strange quark matter with dynamically generated quark masses (hep-ph/9810529)](https://arxiv.org/pdf/hep-ph/9810529)
