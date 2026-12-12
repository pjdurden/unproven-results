# A confining scalar potential must have a global vacuum with non-positive energy

- Hypothesis: #18 Stable dark energy is forbidden ([file](../../hypotheses/018-stable-dark-energy-is-forbidden.md), [Lean](../../formal/H018.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [018-a-confining-scalar-potential-must-have-a-global-vacuum-with-try1.lean](018-a-confining-scalar-potential-must-have-a-global-vacuum-with-try1.lean)

## Result

Call the scalar potential confining if it grows without bound in every direction of field space, that is, V(φ) tends to +∞ as |φ| tends to ∞. The result is that in every World satisfying the hypothesis, a confining potential has a true global vacuum p, one with V(p) ≤ V(q) for every field value q, and that vacuum has V(p) ≤ 0. So the deepest vacuum is anti de Sitter or Minkowski, never de Sitter.

In cosmological terms, all moduli cannot be stabilized at large field values with a positive floor on the energy. If the potential walls off every runaway direction, the vacuum energy has to drop to zero or below somewhere. A model of dark energy with a positive minimum value that is also confined in every field direction is therefore excluded.

## How it follows from the hypothesis

1. `V_smooth` makes V of class C², so V is continuous on ℝⁿ.
2. ℝⁿ is a proper space, and a continuous function that tends to +∞ along the cocompact filter reaches its minimum. Mathlib provides this as `Continuous.exists_forall_le`. It gives a point p with V(p) ≤ V(q) for all q.
3. A global minimiser is also a local minimiser: the inequality holds for all q, so it holds in particular for every q near p (`Filter.Eventually.of_forall`).
4. Suppose V(p) > 0. Then p would be a local minimum with positive vacuum energy, which is a metastable de Sitter vacuum, and the hypothesis forbids it. Hence V(p) ≤ 0.

## Why the hypothesis is needed

Take a pure cosmological-constant world: no scalar fields (n = 0), V ≡ 3, Mpl = 1, H ≡ 1. The Friedmann constraint holds (3·1·1 = 0 + 3), and the Klein–Gordon equations hold trivially because there are no fields. With n = 0, field space is a single point, so it is compact. The cocompact filter is then trivial, and the potential counts as confining automatically. Its only vacuum has energy 3 > 0, so the Result fails. This is exactly a stable de Sitter vacuum, the configuration the hypothesis rules out.

```lean
/-- The potential is confining: it grows without bound in every direction of field space. -/
def Confining (w : World) : Prop :=
  Filter.Tendsto w.V (Filter.cocompact (Fin w.n → ℝ)) Filter.atTop

/-- A confining potential has a global vacuum, and its energy is non-positive
(AdS or Minkowski, never de Sitter). -/
def Result (w : World) : Prop :=
  Confining w → ∃ p : Fin w.n → ℝ, (∀ q, w.V p ≤ w.V q) ∧ w.V p ≤ 0
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English claim says what Result says. Under the hypothesis, a confining V has a global minimiser p, and V(p) ≤ 0. The cosmological gloss goes slightly further than the formal statement in two places. First, "Moduli cannot be stabilized at large field values" does not literally follow from it. Second, "a confining dark-energy model with a positive minimum is excluded" is only true in the World/EFT sense. Neither changes the mathematical claim, so I count it as a match.
- **From wild: no.** The hypothesis does no real work here. The existence of a global minimum is standard mathematics: a continuous function that is coercive on the proper space ℝⁿ attains its minimum (`Continuous.exists_forall_le`). The step to V(p) ≤ 0 just applies the hypothesis to that one point, using the fact that a global minimum is also a local minimum. That makes the Result a special case of the hypothesis, restricted to global minima, with a textbook existence lemma attached. Nothing about quantum gravity, rolling, or the Friedmann and Klein–Gordon structure is used. The "Why the hypothesis is needed" counterexample relies on n = 0 making the cocompact filter trivial, so the "confining" condition is satisfied for free there. That shows the hypothesis is logically required, not that it contributes anything beyond restating itself.
- **Novelty: known.** The literature defines de Sitter vacua as local minima with V > 0, and the de Sitter conjecture forbids them. So the conclusion that any minimum, the global one included, is AdS or Minkowski is immediate. No source I found states the "confining potential gives a global vacuum with V ≤ 0" wording explicitly, but it is a trivial corollary rather than a new result. Search: "swampland de Sitter conjecture no positive minimum potential global minimum must be AdS or Minkowski". Sources: https://arxiv.org/abs/1806.08362 ; https://arxiv.org/pdf/1811.08889 ; https://arxiv.org/pdf/1903.06239 ; https://arxiv.org/pdf/2212.06187
- **Verdict:** not worth keeping. It is a special case of the hypothesis attached to a standard existence lemma.

Sources:
- [Obied–Ooguri–Spodyneiko–Vafa, arXiv:1806.08362](https://arxiv.org/abs/1806.08362)
- [Further refining the de Sitter swampland conjecture, arXiv:1811.08889](https://arxiv.org/pdf/1811.08889)
- [The Swampland: Introduction and Review, arXiv:1903.06239](https://arxiv.org/pdf/1903.06239)
- [Lectures on the string landscape and the Swampland, arXiv:2212.06187](https://arxiv.org/pdf/2212.06187)
