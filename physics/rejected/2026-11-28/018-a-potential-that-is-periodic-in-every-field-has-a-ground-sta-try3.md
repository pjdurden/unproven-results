# A potential that is periodic in every field has a ground state with non-positive energy

- Hypothesis: #18 Stable dark energy is forbidden ([file](../../hypotheses/018-stable-dark-energy-is-forbidden.md), [Lean](../../formal/H018.lean))
- Date: 2026-11-28
- Status: REJECTED
- Lean: [018-a-potential-that-is-periodic-in-every-field-has-a-ground-sta-try3.lean](018-a-potential-that-is-periodic-in-every-field-has-a-ground-sta-try3.lean)

## Result
Suppose the scalar potential is unchanged when every field is shifted by any integer, so V(x + m) = V(x) for every integer vector m. This is the case for a landscape made only of axions, where field space is a compact torus. Then V has a global minimum, its true ground state, and the energy there is at most zero. So a purely periodic axion potential cannot keep the vacuum energy positive everywhere. If the vacuum energy is positive anywhere, it cannot be explained as a positive floor on the potential: somewhere the potential must drop to zero or below.

## How it follows from the hypothesis
1. The potential V is C², so it is continuous.
2. The unit cube K = [0,1]ⁿ is compact and nonempty. A continuous function on a compact set reaches its smallest value, so there is a point p in K with V(p) ≤ V(y) for every y in K.
3. Any field point x can be split into its fractional parts plus its integer parts: x = fract(x) + ⌊x⌋. Here fract(x) lies in K and ⌊x⌋ is an integer vector. Because V is periodic, V(x) = V(fract(x)).
4. Steps 2 and 3 together give V(p) ≤ V(x) for every x in field space, so p is a global minimum.
5. A global minimum is also a local minimum.
6. The hypothesis says no local minimum has positive energy. So V(p) ≤ 0.

## Why the hypothesis is needed
Compactness alone only shows that a ground state exists. It says nothing about the sign of its energy. A potential that is a positive constant, V ≡ 3 with H ≡ 1, satisfies the Klein–Gordon and Friedmann equations and is trivially periodic. Every point of it is a de Sitter minimum with V = 3 > 0, so the Result fails there. Only the ban on metastable de Sitter vacua rules out a positive floor on a periodic potential.

```lean
/-- Axion-landscape ground state: if the potential is invariant under integer shifts of all
fields (compact toroidal field space), then it has a global minimum, and the vacuum energy
there is non-positive. -/
def Result (w : World) : Prop :=
  (∀ (x : Fin w.n → ℝ) (m : Fin w.n → ℤ), w.V (x + fun i => (m i : ℝ)) = w.V x) →
    ∃ p : Fin w.n → ℝ, (∀ x, w.V p ≤ w.V x) ∧ w.V p ≤ 0
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: Verdict: not worth keeping.

**MATCH.** The English says what Result says. If V is unchanged by every integer shift, then V has a global minimum p and V(p) ≤ 0. The physics framing (an axion landscape is a torus, so a positive floor is impossible) is a fair gloss and adds no extra claim. The headline leaves out "under the hypothesis", but the body says it plainly. So the match passes.

**FROM_WILD.** The argument has two parts, and neither one uses the wild part of the hypothesis in a meaningful way.
- (a) That a global minimum exists comes from ordinary mathematics. V is continuous and periodic, so it is effectively a function on a compact torus, and the extreme value theorem applies. The hypothesis plays no role here.
- (b) The sign comes from noting that a global minimum is also a local minimum, then applying the hypothesis "no local min with V > 0" to that one point. That is a direct special case of the hypothesis. The step that leans on the conjecture is a one-line restatement of it, limited to periodic potentials.

The physics content is no more than "the dS conjecture forbids a positive minimum, and periodic potentials have minima". The "Why the hypothesis is needed" counterexample (V ≡ 3) only shows that the hypothesis cannot be dropped. It does not show that the hypothesis is doing any real work. On top of that, this Lean World is an unconstrained toy. Any V with n = 0 and any constant V satisfies KG and Friedmann trivially, so the "modelling assumptions" constrain nothing.

**NOVELTY.** It is already in the literature that the dS conjecture conflicts with periodic axion potentials that have positive-energy minima. The refined conjecture is described as compatible precisely when the axion minimum has vanishing energy. Emelin & Tatar discuss how extra moduli resolve the tension. The extreme value theorem on a torus is textbook.

Searches: "de Sitter swampland conjecture axion periodic potential minimum non-positive vacuum energy".

Sources:
- [arXiv:1811.04664](https://arxiv.org/pdf/1811.04664v1): the original dS conjecture is problematic for axion potentials, the refined one is compatible when V = 0 at the minimum, and positive-energy axion minima are excluded.
- [arXiv:1811.07378](https://arxiv.org/abs/1811.07378) (Emelin & Tatar, axion extrema and the dS criteria)
- [arXiv:1811.05463](https://arxiv.org/pdf/1811.05463) (racetrack axion potentials and the dS conjectures)
- [arXiv:1809.00478](https://pdf.arxiv.org/pdf/1809.00478) (the refined dS conjecture)
