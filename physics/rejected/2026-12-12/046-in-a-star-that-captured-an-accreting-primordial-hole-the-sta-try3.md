# In a star that captured an accreting primordial hole, the star outweighs the hole from the early epoch on and exceeds the Eddington mass of the accretion power throughout its life

- Hypothesis: #46 Some stars have black holes in their cores ([file](../../hypotheses/046-some-stars-have-black-holes-in-their-cores.md), [Lean](../../formal/H046.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [046-in-a-star-that-captured-an-accreting-primordial-hole-the-sta-try3.lean](046-in-a-star-that-captured-an-accreting-primordial-hole-the-sta-try3.lean)

## Result

Take a world with a star whose primordial black hole was captured at birth and is seen accreting while the star looks ordinary. Then there is a star s, a hole b and a time t0 in the star's life such that:

1. The accretion power at t0 is positive, and it is less than twice the main sequence luminosity for the star's mass at t0.
2. **Mass ordering back to the early epoch.** At every time τ from just after the end of the early epoch to the end of the star's life, the hole is lighter than the star's mass at birth. This covers the whole stretch before any star formed.
3. **Eddington mass bound for the whole life.** At every moment of the star's life, the star's Eddington luminosity 4πGcM(τ)/κ is strictly greater than the accretion power seen at t0. This includes times before t0, when the accretion had not yet been observed.
4. **The hole stays heavy after t0.** From t0 to the star's death, the hole's own Eddington luminosity never falls below the accretion power seen at t0.

## How it follows from the hypothesis

1. **Monotone growth (`m_mono`, `m_le`).** The growth law gives the hole's mass a derivative (1 − eff)·acc ≥ 0 at every time after it formed. By the monotonicity theorem for nonnegative derivatives on the convex set (formed, ∞), the hole's mass never decreases after formation.
2. **Using "primordial".** The hole formed at or before tEarly, and tEarly < onset < birth ≤ t0. So every time after tEarly lies in the range where step 1 applies. This is what lets the comparison reach back before the star existed.
3. **Using "captured at birth".** The capture time tc is at or before birth, so the hole is in the core at every time in [birth, stop]. That makes the axiom m < M and the Eddington axiom hold at all those times.
4. **Eddington bound in multiplied form (`edd_mul`).** Multiplying the Eddington axiom by κ > 0 gives κ·Lacc ≤ 4πGc·m.
5. **Part 4.** For τ ≥ t0: κ·Lacc(t0) ≤ 4πGc·m(t0) ≤ 4πGc·m(τ), by steps 4 and 1.
6. **Part 3, split into two cases.**
   - If τ ≤ t0: κ·Lacc(t0) ≤ 4πGc·m(t0) < 4πGc·M(t0) ≤ 4πGc·M(τ). The middle step is m < M in the core, and the last step is that stars only lose mass after birth.
   - If τ ≥ t0: use step 5, then m(τ) < M(τ).
7. **Part 2, split into two cases.**
   - If τ ≤ birth: m(τ) ≤ m(birth) < M(birth), by steps 1 and 2 and then m < M at birth.
   - If τ ≥ birth: m(τ) < M(τ) ≤ M(birth).
8. **Part 1.** The ordinary-looking condition gives L ≤ Lms + tol·Lms, and tol < 1. Together with Lacc < L from the hypothesis, this gives Lacc < 2·Lms(M).

## Why the hypothesis is needed

In the world `demoW 0`, every modelling axiom holds, but the hole does not accrete. The accretion power is then identically zero, so part 1 fails and the Result is false. That is the content of `needs`.

Each wild ingredient does specific work:
- **Primordial origin** is what carries the mass comparison back past the onset of star formation, to just after tEarly. A hole formed later would give no constraint over that stretch.
- **Capture at birth** is what keeps the hole inside the core for the whole stellar phase. Without that, the Eddington and mass bounds could not be applied at every time in the star's life.
- **Ordinary appearance together with visible accretion** ties the accretion power to the main sequence relation.

```lean
/-- A star s and a hole b, with a time t0 in the star's life, such that: the accretion power at
t0 is positive and below twice the main sequence luminosity for the star's mass; the hole is
lighter than the star's birth mass at every time after the early epoch up to the star's death;
the star's Eddington luminosity exceeds the accretion power at t0 at every moment of its life;
and the hole's own Eddington luminosity stays at least that large from t0 until death. -/
def Result (w : World) : Prop :=
  ∃ (s : Fin w.D.nS) (b : Fin w.D.nH) (t0 : ℝ), t0 ∈ Set.Icc (w.D.birth s) (w.D.stop s) ∧
    0 < w.D.Lacc b t0 ∧ w.D.Lacc b t0 < 2 * w.D.Lms (w.D.M s t0) ∧
    (∀ τ ∈ Set.Ioc w.D.tEarly (w.D.stop s), w.D.m b τ < w.D.M s (w.D.birth s)) ∧
    (∀ τ ∈ Set.Icc (w.D.birth s) (w.D.stop s),
      w.D.kappa * w.D.Lacc b t0 < 4 * Real.pi * w.D.G * w.D.c * w.D.M s τ) ∧
    (∀ τ ∈ Set.Icc t0 (w.D.stop s),
      w.D.kappa * w.D.Lacc b t0 ≤ 4 * Real.pi * w.D.G * w.D.c * w.D.m b τ)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The detailed English list matches Result item by item. Item 1 is 0 < Lacc(t0) < 2·Lms. Item 2 is m(τ) < M(birth) for τ in (tEarly, stop]. Item 3 is κ·Lacc(t0) < 4πGc·M(τ) over [birth, stop]. Item 4 is κ·Lacc(t0) ≤ 4πGc·m(τ) over [t0, stop]. The title is looser in two places. It says "the star outweighs the hole", but the comparison is against the star's birth mass, not its mass at τ (the star does not exist before onset). It also says "from the early epoch on" where Result has an open endpoint just after tEarly. The body states both points correctly, so I count it as a match, but only just.
- **FROM_WILD: NO.** All of the content comes from the modelling axioms, not from the wild claim:
  - The Eddington axiom times κ, plus the axiom that m < M in the core, gives κ·Lacc ≤ 4πGc·m < 4πGc·M. This is just the standard "the accretor must exceed the Eddington mass for its luminosity" statement.
  - Monotone growth (from the `growth` axiom with eff < 1 and acc ≥ 0) plus mass loss only after birth (`M_anti`) push the bound across times.
  - Item 1 is an algebra artifact: L ≤ (1 + tol)·Lms with tol < 1 gives L < 2·Lms, and Lacc < L.

  The hypothesis does little real work. It supplies an in-core hole with positive accretion, which only instantiates the axioms. "Primordial" only extends the time domain where the axioms apply: it lets the comparison reach back to tEarly, which says nothing physical since the star did not exist then. "Captured at birth" only makes the in-core axioms hold on [birth, stop]. Any in-core accreting hole of any origin gives the same Eddington and mass bounds, so this is a modelling consequence with decorative use of the wild part. The `needs` counterexample (`demoW 0`) only shows that positive accretion is required. It does not show that the primordial or capture assumptions are required.
- **NOVELTY: KNOWN.** The Hawking-star papers already cap black-hole luminosity at the Eddington limit (luminosity = min of Bondi and Eddington). M_BH < M_star and the Eddington-mass bound are textbook. Nothing here is new.

  Searched "Hawking stars primordial black hole Eddington limited accretion stellar core Bellinger Caplan 2023". I didn't open the original 2023 paper. The Eddington-cap detail comes from follow-up papers' summaries of it, and one 2026 paper disputes that the cap applies.

Sources:
- [Bellinger et al. 2023, arXiv:2312.07647](https://arxiv.org/abs/2312.07647)
- [ar5iv version](https://ar5iv.labs.arxiv.org/html/2312.07647)
- [Caplan et al. 2024, arXiv:2406.17052 (Hawking stars, Eddington/Bondi accretion schemes)](https://arxiv.org/html/2406.17052v2)
- [Accretion of Primordial Black Holes in Stellar Interiors, arXiv:2606.02726](https://arxiv.org/pdf/2606.02726)
- [Springer s10509-024-04270-1](https://link.springer.com/content/pdf/10.1007/s10509-024-04270-1.pdf)
