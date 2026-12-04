# A confining potential must have its ground state at non-positive energy

- Hypothesis: #18 Stable dark energy is forbidden ([file](../../hypotheses/018-stable-dark-energy-is-forbidden.md), [Lean](../../formal/H018.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [018-a-confining-potential-must-have-its-ground-state-at-non-posi-try1.lean](018-a-confining-potential-must-have-its-ground-state-at-non-posi-try1.lean)

## Result
Suppose the scalar potential is confining, meaning V(φ) → +∞ whenever the fields go to infinity in field space. Then the true ground state is Minkowski or anti-de Sitter. More precisely, there is a point p in field space where V has its global minimum, and V(p) ≤ 0.

So moduli stabilization and an everywhere-positive vacuum energy cannot hold together. If every direction in field space is lifted, the potential has to reach zero or a negative value somewhere.

## How it follows from the hypothesis
1. The potential V is C², so it is continuous.
2. Field space ℝⁿ is a proper metric space, and V is confining, so V tends to +∞ along the cocompact filter. A continuous function with these properties attains a global minimum at some point p.
3. A global minimum is also a local minimum. The inequality V(p) ≤ V(q) holds for every q, so it holds near p.
4. Suppose V(p) > 0. Then p would be a metastable de Sitter vacuum, which the hypothesis forbids. So V(p) ≤ 0.

## Why the hypothesis is needed
Take the world with no scalar fields, V ≡ 3, M_pl = 1 and H ≡ 1. This is a pure positive cosmological constant, and it satisfies the Friedmann constraint. Its field space is a single point, which is compact. The cocompact filter is therefore trivial, and V is vacuously confining. Its only point is a global minimum with V = 3 > 0, so the Result fails. Without the swampland condition, a confining potential can have a positive ground state.

```lean
/-- The potential is confining: it grows without bound at infinity in field space. -/
def Confining (w : World) : Prop :=
  Filter.Tendsto w.V (Filter.cocompact (Fin w.n → ℝ)) Filter.atTop

/-- For a confining potential, the global ground state has non-positive vacuum energy. -/
def Result (w : World) : Prop :=
  Confining w → ∃ p : Fin w.n → ℝ, (∀ q, w.V p ≤ w.V q) ∧ w.V p ≤ 0
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match:** The English claim says the same thing as `Result`. If V is confining, it has a global minimum p, and V(p) ≤ 0. The extra wording ("Minkowski or AdS ground state", "stabilization and everywhere-positive vacuum energy can't coexist") just restates that. The counterexample showing the hypothesis is needed (n = 0, V ≡ 3) is also correct. With n = 0 the field space is compact, so the cocompact filter is ⊥ and `Tendsto` holds vacuously. That makes the counterexample a degenerate edge case, not a physical one. It shows only that the hypothesis can't be removed formally.
- **From wild:** No. The argument is the extreme value theorem plus one direct use of the hypothesis. A continuous function on ℝⁿ that goes to +∞ along the cocompact filter attains its minimum. That is standard mathematics and has nothing to do with the swampland. A global minimum is a local minimum, so "no local minimum with V > 0" forces V(p) ≤ 0. That is the hypothesis applied at one point, a special case of it. The swampland input amounts to "a positive minimum is forbidden, so the minimum is not positive." The confining assumption only guarantees that a minimum exists. No physics content is used: the KG equations, the Friedmann constraint, Mpl and the trajectory φ(t), H(t) play no part. Nothing is derived about rolling or time-varying dark energy either, which is the physically interesting consequence.
- **Novelty:** One search. It is folklore that, under the dS conjecture, any global minimum of a bounded-below potential must be Minkowski or AdS. The Higgs near-criticality paper says it explicitly for the refined conjecture: the global minimum "is constrained to be firstly negative," and "a dS space cannot be ascribed to a global minimum." The non-strict ≤ 0 version follows immediately from the definitions. I did not find a source stating the exact "confining potential" wording, but the content is a trivial corollary.
- **Verdict:** Not worth keeping. It is a decorative corollary: existence of a minimum plus the hypothesis applied at that one point.

Sources:
- [Higgs potential near-criticality from a de Sitter swampland-like condition (ar5iv 1902.04559)](https://ar5iv.labs.arxiv.org/html/1902.04559)
- [arXiv 1902.04559v2 pdf](https://arxiv.org/pdf/1902.04559v2)
- [The de Sitter swampland conjecture and supersymmetric AdS vacua (1808.05040)](https://arxiv.org/pdf/1808.05040)
- [Distance and de Sitter Conjectures on the Swampland (1810.05506)](https://arxiv.org/pdf/1810.05506)
- [JHEP04(2023)139](https://link.springer.com/doi/10.1007/JHEP04(2023)139)
