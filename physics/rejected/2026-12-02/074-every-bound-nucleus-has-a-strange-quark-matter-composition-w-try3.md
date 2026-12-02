# Every bound nucleus has a strange quark matter composition with exactly the same energy per baryon

- Hypothesis: #74 Strange matter is the true ground state ([file](../../hypotheses/074-strange-matter-is-the-true-ground-state.md), [Lean](../../formal/H074.lean))
- Date: 2026-12-02
- Status: REJECTED
- Lean: [074-every-bound-nucleus-has-a-strange-quark-matter-composition-w-try3.lean](074-every-bound-nucleus-has-a-strange-quark-matter-composition-w-try3.lean)

## Result
Assume strange matter is the true ground state. Take any bound nucleus (Z, A), including ⁵⁶Fe and every heavier or lighter species. Then some electrically neutral bulk quark matter composition contains a strictly positive amount of strange quarks and has exactly the same energy per baryon as that atom. So the energy spectrum of strange quark matter crosses the energy of every nucleus. Every atom has a strange quark matter state of exactly equal energy per baryon.

## How it follows from the hypothesis
1. **Ground state.** The hypothesis together with the background facts (`metastable`) gives a neutral ground-state composition g with strangeness ys > 0. Its energy is strictly below the energy of every bound nucleus.
2. **Atom composition.** For a bound nucleus (Z, A), the flavour-preserving composition a = ((A+Z)/A, (2A−Z)/A, 0, Z/A) is neutral (`atom_neutral`). By `atom_stable`, its quark-matter energy is strictly above the energy of the atom.
3. **Straight path.** The neutrality constraints are linear, so every point on the segment (1−t)·g + t·a with t ∈ [0,1] is neutral (`Neutral.mix`).
4. **Energy is continuous along the path.** The map from t to quarkE at that point is a continuous function composed with a continuous path into ℝ⁴.
5. **Intermediate value theorem.** At t = 0 the energy is below nucE Z A, and at t = 1 it is above. So some t ∈ [0,1] gives energy exactly nucE Z A. That t is not 1, because the energy at t = 1 is strictly above nucE Z A. So t < 1.
6. **Positive strangeness.** At that point the strangeness is (1−t)·ys. This is strictly positive because t < 1 and ys > 0.

## Why the hypothesis is needed
Take a world where every quark matter composition sits at 940 MeV and every nucleus at 930 MeV. All background axioms hold, but no quark matter composition is degenerate with ⁵⁶Fe, so Result fails. The crossing needs some neutral composition to lie below the nuclear energy, which is exactly what the Bodmer–Witten claim provides. Without it, the background facts only put quark matter above nuclei.

```lean
/-- Every bound nucleus is exactly energy-degenerate (per baryon) with some neutral bulk quark
matter composition that contains strange quarks. -/
def Result (w : World) : Prop :=
  ∀ Z A, w.bound Z A →
    ∃ yu yd ys ye, Neutral yu yd ys ye ∧ 0 < ys ∧ w.quarkE yu yd ys ye = w.nucE Z A
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **MATCH.** The English says what `Result` says: for every bound (Z, A) there is a neutral composition with ys > 0 whose `quarkE` equals `nucE Z A` exactly. The physics wording ("the spectrum crosses every nucleus", "a state of exactly equal energy") adds nothing the formal statement doesn't contain.
- **FROM_WILD.** The result is the intermediate value theorem applied to things already in the hypothesis and axioms. Not worth keeping:
  - The bottom end of the IVT comes from `Hypothesis`: some neutral composition lies below ⁵⁶Fe. The top end comes from the axiom `atom_stable`. Continuity comes from the axiom `quarkE_cont`. Strangeness ys > 0 comes from `ud_unstable` plus t < 1.
  - The only thing used from the wild claim is that *some* neutral quark matter lies below iron. The ground-state minimality clause is never used. So the wild part acts as one endpoint of a textbook IVT argument. Once one composition sits below a given energy and another sits above it, the continuous function on the segment between them hits that energy. That is mathematics, not physics.
  - The conclusion has no physical content. The degenerate points are generic, non-β-equilibrium mixtures along an arbitrary straight line in composition space. Exact equality of a continuous function with a constant at such a point predicts nothing: no decay channel, no observable, no constraint on strangelets or strange stars.
  - The "why the hypothesis is needed" counterexample only shows that you need *some* point below the nuclear energy. That is the trivial instantiation the referee criteria rule out.
- **NOVELTY.** One standard search ("strange quark matter composition energy per baryon degenerate with every nucleus intermediate value non-beta-equilibrium") turned up nothing stating this degeneracy claim. It is probably unpublished because it is a trivial IVT corollary with no physical use, not because it is new. The search did turn up the general background (930.4 MeV benchmark, 3-flavour below 2-flavour, the Holdom–Ren–Zhang "Quark matter may not be strange" counterpoint), none of which bears on this result.
- **Verdict:** Discard. The proof is correct but the result is an IVT corollary that adds nothing physical to the hypothesis.

Sources:
- [Quark matter may not be strange (arXiv:1707.06610)](https://arxiv.org/abs/1707.06610v2)
- [PRL 120, 222001](https://doi.org/10.1103/physrevlett.120.222001)
- [Strange Quark Matter and Compact Stars (astro-ph/0407155)](https://arxiv.org/pdf/astro-ph/0407155)
- [astro-ph/9708134](https://web3.arxiv.org/pdf/astro-ph/9708134)
- [Quark matter in compact stars (0809.4228)](https://arxiv.org/pdf/0809.4228)
