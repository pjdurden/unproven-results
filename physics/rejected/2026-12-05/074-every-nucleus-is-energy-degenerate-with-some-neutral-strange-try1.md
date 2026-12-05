# Every nucleus is energy-degenerate with some neutral strange quark matter

- Hypothesis: #74 Strange matter is the true ground state ([file](../../hypotheses/074-strange-matter-is-the-true-ground-state.md), [Lean](../../formal/H074.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [074-every-nucleus-is-energy-degenerate-with-some-neutral-strange-try1.lean](074-every-nucleus-is-energy-degenerate-with-some-neutral-strange-try1.lean)

## Result
Take any bound nucleus (Z, A), with energy per baryon E = nucE(Z, A). Under the hypothesis there is an electrically neutral composition of bulk quark matter that contains strange quarks (ys > 0) and has energy per baryon exactly equal to E. So every nucleus in the nuclear chart, iron included, has an exactly degenerate partner among the neutral strange quark-matter states. The partner lies in the region between two-flavour and strange matter. This means a threshold between the nucleus and the strange ground state always exists.

## How it follows from the hypothesis
1. **Mixing preserves neutrality (`neutral_mix`).** Neutral compositions form a convex set. If two compositions are neutral, then every weighted mix (1 - t)·a + t·b with t in [0, 1] is also neutral. Non-negativity holds term by term. Baryon number and charge neutrality are linear, so each one is a weighted sum of the two endpoint equations.
2. **The strange ground state (`metastable`).** From the hypothesis there is a neutral ground state g with g_s > 0. Its energy is strictly below every bound nucleus.
3. **The two endpoints.** For a bound nucleus (Z, A), `atom_neutral` and `bound_valid` show that the atom's own flavour content a is neutral and has no strange quarks. `atom_stable` gives quarkE(a) > nucE(Z, A). Step 2 gives quarkE(g) < nucE(Z, A).
4. **A continuous path.** Let f(t) = quarkE((1 - t)·a + t·g). This function is continuous because quarkE is jointly continuous. Also f(0) = quarkE(a) and f(1) = quarkE(g).
5. **Intermediate value theorem.** Since f(1) < E < f(0), the IVT (`intermediate_value_Icc'`) gives some t in [0, 1] with f(t) = E. By step 1 the composition at t is neutral.
6. **The degenerate point contains strange quarks.** t cannot be 0, because f(0) > E. So t > 0, and the strangeness of the mix is t·g_s > 0.

## Why the hypothesis is needed
Without it, quark matter can sit entirely above every nucleus. Take the world where every nucleus has 930 MeV per baryon and every quark-matter composition has 940 MeV per baryon. All World axioms hold there. No quark composition has iron's energy, so the Result fails for ⁵⁶Fe. The hypothesis provides an endpoint that lies below the nucleus. The IVT then forces the energy curve to cross the nucleus's energy, and the strangeness of that endpoint makes the crossing point strange.

```lean
/-- For every bound nucleus there is a neutral strange quark-matter composition whose energy per
baryon equals that of the nucleus exactly. -/
def Result (w : World) : Prop :=
  ∀ Z A, w.bound Z A → ∃ yu yd ys ye, Neutral yu yd ys ye ∧ 0 < ys ∧
    w.quarkE yu yd ys ye = w.nucE Z A
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **MATCH fails.** Result says only this: for each bound (Z, A), some neutral composition with ys > 0 has quarkE equal to nucE(Z, A). The English claims more:
  - It says the partner "lies in the region between two-flavour and strange matter." Result does not say this; the segment exists only inside the proof.
  - It says this "means a threshold between the nucleus and the strange ground state always exists." Result says nothing about thresholds or reaction paths. A frozen bulk composition that happens to have the same energy per baryon is not a physical threshold. Nothing ties it to pressure balance, finite size, or a weak-decay path.
  - Calling it an "exactly degenerate partner" makes an arbitrary level-set point sound physically meaningful.
- **FROM_WILD fails.** The proof is the intermediate value theorem applied to a function the modelling axioms declare continuous (`quarkE_cont`). The upper endpoint comes from a modelling axiom (`atom_stable`). The hypothesis supplies only one fact: some neutral point with strangeness lies below nucE(Fe). Its main claim, that this point is the global minimum, is never used. The result holds for *any* neutral strange composition below iron, with or without Bodmer–Witten. The counterexample world shows only that you need *some* point below E, which you need for any IVT argument. Strangeness comes from `ud_unstable` plus t > 0, which is again bookkeeping. Physically the statement is empty: a continuous function on a convex set that takes values above and below E takes the value E somewhere. This is a trivial, decorative use of the hypothesis, so NO.
- **Novelty.** I ran one search for an IVT or "degenerate composition" statement in the strange-matter literature and found nothing. It is almost certainly unpublished because it has no content, not because it is new. The search only turned up the standard Bodmer–Witten window criterion: 2-flavour matter above 930 MeV and 3-flavour matter below. That criterion is already assumed in the World structure. Sources: [arXiv:1612.00755](https://arxiv.org/pdf/1612.00755), [astro-ph/0407155](https://arxiv.org/pdf/astro-ph/0407155), [arXiv:1210.1968](https://arxiv.org/pdf/1210.1968v1), [arXiv:2007.04494](https://arxiv.org/pdf/2007.04494), [arXiv:1510.04362](https://arxiv.org/pdf/1510.04362).
- **Verdict:** don't keep it.
