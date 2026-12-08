# Every periodic (axion-type) potential has a Minkowski or AdS global vacuum

- Hypothesis: #18 Stable dark energy is forbidden ([file](../../hypotheses/018-stable-dark-energy-is-forbidden.md), [Lean](../../formal/H018.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [018-every-periodic-axion-type-potential-has-a-minkowski-or-ads-g-try2.lean](018-every-periodic-axion-type-potential-has-a-minkowski-or-ads-g-try2.lean)

## Result
Take any World that satisfies the hypothesis, and suppose its potential is periodic under a cubic lattice of period L > 0. That means V(p + L·k) = V(p) for every integer vector k, which is the defining property of a pure axion landscape. Then V has a global minimum p. That minimum is a true vacuum (∇V(p) = 0), and its energy is not positive: V(p) ≤ 0. So no periodic potential can stay strictly positive everywhere. If such a landscape has dark energy, it is always an excitation above a Minkowski or AdS ground state, never a raised positive floor.

## How it follows from the hypothesis
1. **Reduction to one cell.** Set k_i = ⌊p_i / L⌋. By periodicity, V(p) = V(p − L·k), and p − L·k lies in the cube [0, L]ⁿ (lemma `reduce`).
2. **Compactness.** The cube [0, L]ⁿ is compact and nonempty, and V is continuous because it is C². So V reaches a minimum on the cube at some point p (`IsCompact.exists_isMinOn`).
3. **Global minimum.** By step 1, every value of V is a value taken on the cube. So V(p) ≤ V(q) for every q in field space.
4. **Vacuum.** A global minimum is a local minimum, so its gradient vanishes (`IsLocalMin.fderiv_eq_zero`).
5. **Sign of the vacuum energy.** p is a local minimum. If V(p) > 0, p would be a metastable de Sitter vacuum, which the hypothesis rules out. So V(p) ≤ 0.

## Why the hypothesis is needed
The constant potential V ≡ 3 with no fields (Mpl = 1, H ≡ 1) is a consistent World and is trivially periodic for any L. Its global minimum has energy 3 > 0, so Result fails for it (`needs`). Without the conjecture, a periodic potential can sit entirely above zero, as in an axion potential with a positive constant uplift. The hypothesis is applied to a point that the argument has to construct first: the potential's global minimum, which exists only because of periodicity and compactness. It is not applied to a point given in advance.

```lean
/-- In any World, a potential periodic under the lattice `L ℤⁿ` has a global minimum that
is a critical point (a vacuum) with non-positive energy. -/
def Result (w : World) : Prop :=
  ∀ L : ℝ, 0 < L →
    (∀ (p : Fin w.n → ℝ) (k : Fin w.n → ℤ), w.V (p + fun i => L * (k i : ℝ)) = w.V p) →
    ∃ p : Fin w.n → ℝ, (∀ q, w.V p ≤ w.V q) ∧ fderiv ℝ w.V p = 0 ∧ w.V p ≤ 0
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English matches Result: a global minimum exists, ∇V = 0 there, and V ≤ 0 there. "Minkowski or AdS" is a fair reading of V ≤ 0. The last sentence ("an excitation above a Minkowski or AdS ground state") adds interpretation, not extra mathematical content. One small point: for n = 0, Result is just "no constant positive V", which the English also covers.
- **FROM_WILD: NO.** The hypothesis is only applied to one point. It says no local minimum has V > 0. Result says a particular local minimum, the global one, has V ≤ 0. Everything else is standard math with no physics in it: a periodic continuous function reaches a global minimum on a compact cell (extreme value theorem plus reduction to one cell), and the gradient vanishes at an interior minimum (Fermat). Result is just the hypothesis applied to a point that compactness guarantees exists. The claim that "the hypothesis is applied to a point that the argument has to construct first" changes nothing, because that construction is a textbook lemma. The modelling assumptions (Klein–Gordon equation, Friedmann constraint, Mpl, H, φ) are never used, so the cosmology plays no role. The `needs` counterexample only shows the hypothesis isn't redundant; it doesn't show the hypothesis is used in a meaningful way. The "positive" deduction is also weak: it only rules out a periodic potential with a positive floor, i.e. it only says V must reach a value ≤ 0 somewhere.
- **NOVELTY: KNOWN.** That the dS conjecture forbids positive-energy minima of axion (periodic) potentials, including uplifted cosine potentials, is standard in the swampland literature. Much of that literature goes further, because periodic potentials also have dS maxima and saddles where the gradient vanishes, which is why the gradient criterion had to be refined. Result is the weaker, minima-only special case. My search turned up the surrounding discussion but no paper stating the Lean lemma word for word. It is still a one-line corollary that people working on swampland conjectures assume.
- **Verdict:** Not worth keeping. It is a trivial instantiation of the hypothesis plus the extreme value theorem.

Search: "de Sitter swampland conjecture periodic axion potential minimum must be non-positive AdS Minkowski"

Sources:
- [Emelin–Tatar, Axion hilltops, Kähler modulus quintessence and the swampland criteria (arXiv:1811.07378)](https://arxiv.org/abs/1811.07378)
- [Racetrack potentials and the de Sitter swampland conjectures (arXiv:1811.05463)](https://arxiv.org/pdf/1811.05463)
- [Lectures on naturalness, string landscape and multiverse (arXiv:2008.10625)](https://arxiv.org/pdf/2008.10625) (notes that the original conjecture excludes axion maxima and the refined one still forbids stable dS)
- [From swampland to phenomenology and back (arXiv:1904.05357)](https://arxiv.org/pdf/1904.05357)
- [arXiv:1811.04664](https://arxiv.org/pdf/1811.04664v1)
- [Purely non-perturbative AdS vacua and the swampland (arXiv:2104.10186)](https://arxiv.org/pdf/2104.10186)
