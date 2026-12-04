# Every nucleus has a strange quark matter composition with exactly its energy

- Hypothesis: #74 Strange matter is the true ground state ([file](../../hypotheses/074-strange-matter-is-the-true-ground-state.md), [Lean](../../formal/H074.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [074-every-nucleus-has-a-strange-quark-matter-composition-with-ex-try1.lean](074-every-nucleus-has-a-strange-quark-matter-composition-with-ex-try1.lean)

## Result
Assume the Bodmer–Witten hypothesis. Take any bound nucleus (Z, A), including ⁵⁶Fe and every heavier or lighter one. Then some electrically neutral bulk quark-matter composition with a strictly positive strange-quark content has exactly the same energy per baryon as that nucleus.

So the strangeness axis always contains a degeneracy point for each nucleus. Below some nonzero strangeness, quark matter is heavier than the nucleus. Past that point it can be lighter. The crossing is exact and never happens at zero strangeness.

## How it follows from the hypothesis
1. The hypothesis gives a neutral composition g = (yu, yd, ys, ye) whose energy is below every nucleus, and the earlier `metastable` theorem shows its strangeness ys is greater than 0.
2. The world's structure says (Z, A) is valid (0 < A, Z ≤ A). So the atom's own flavour content a = ((A+Z)/A, (2A−Z)/A, 0, Z/A) is a neutral composition (`atom_neutral`). The `atom_stable` field says its quark energy lies strictly above the nucleus energy.
3. Neutrality is preserved by straight-line mixing: every point (1−t)a + t g with t in [0,1] is neutral (`neutral_mix`). The constraints are linear and the non-negativity conditions are preserved.
4. Write f(t) for the quark energy along this segment. f is continuous because `quarkE` is continuous. Also f(0) is greater than the nucleus energy (step 2), and f(1) is less than it (step 1).
5. The intermediate value theorem gives some t in [0,1] with f(t) equal to the nucleus energy.
6. t cannot be 0, because f(0) is strictly greater than the nucleus energy. So t > 0, and the strangeness at that point is t·ys > 0.

## Why the hypothesis is needed
The background facts alone allow quark matter of every composition to sit at 940 MeV while every nucleus sits at 930 MeV. That world satisfies all the fields of `World`, but no quark composition is degenerate with any nucleus, so the Result fails (`needs`). The crossing point exists only because the hypothesis puts some strange composition below the nuclei, while flavour-preserving conversion stays above them.

```lean
/-- For every bound nucleus there is a neutral bulk quark-matter composition carrying strange
quarks whose energy per baryon equals exactly that of the nucleus. -/
def Result (w : World) : Prop :=
  ∀ Z A, w.bound Z A → ∃ yu yd ys ye, Neutral yu yd ys ye ∧ 0 < ys ∧
    w.quarkE yu yd ys ye = w.nucE Z A
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **MATCH:** The English claims more than `Result` proves. `Result` only says each bound nucleus has at least one neutral composition with ys > 0 whose `quarkE` equals `nucE Z A`. The English adds three things that are not proved:
  - "Below some nonzero strangeness, quark matter is heavier … past that point it can be lighter." This assumes a single crossing, or an ordering along a "strangeness axis". `Result` proves nothing like that, and the IVT path in the proof mixes all four coordinates, not strangeness alone.
  - "The crossing … never happens at zero strangeness." This is not proved, and the `World` axioms do not imply it. `ud_unstable` only puts ys = 0 matter above ⁵⁶Fe. `atom_stable` only puts the atom's own flavour composition above that nucleus. A lighter nucleus with nucE > nucE(Fe) can therefore have the same energy as some other ys = 0 neutral composition.
  - "So the strangeness axis always contains a degeneracy point for each nucleus" also implies a structure that does not exist in the formal statement.
- **FROM_WILD:** The only physics the hypothesis supplies is "some neutral composition lies below ⁵⁶Fe", and `metastable` already shows that composition has ys > 0. Everything else comes from modelling assumptions:
  - `atom_stable` provides the point above the nucleus.
  - `quarkE_cont` provides continuity.
  - The intermediate value theorem turns "one point above, one below" into "one point equal".

  So `Result` is the hypothesis (or `metastable`) plus standard maths, and it is weaker in content than `metastable`. Also, a composition of bulk quark matter that happens to have exactly a nucleus's energy has no physical meaning. Nothing is in equilibrium at that point, nothing can be observed there, and no strong or weak process goes through it. The `needs` countermodel only shows that the hypothesis is not completely unused, not that the result depends on the bold part of it. This is a decorative corollary.
- **NOVELTY:** I searched for "strange quark matter energy per baryon equal to nucleus intermediate strangeness fraction degeneracy Bodmer-Witten". I found standard work on Bodmer–Witten stability: the 930 MeV ⁵⁶Fe benchmark, minimising E/A over strangeness fraction (hep-ph/0110091), and model dependence. None of it states this "degeneracy point" result. It is not in the literature because it is a trivial IVT consequence with no physical content, not because it is new.
- **Verdict:** Do not keep it.

Sources:
- [Stability of strange quark matter (hep-ph/0110091)](https://ar5iv.arxiv.org/html/hep-ph/0110091)
- [Conditions for the existence of stable strange quark matter (1612.00755)](https://arxiv.org/pdf/1612.00755)
- [Strange Quark Matter and Compact Stars (astro-ph/0407155)](https://arxiv.org/pdf/astro-ph/0407155)
- [arXiv 1210.1968](https://arxiv.org/pdf/1210.1968v1)
- [Strange stars in the Field Correlator Method (1104.3352)](https://arxiv.org/pdf/1104.3352)
