# White-hole dark matter that will vanish later must have been born early: future losses by time T are capped by the stock already formed at a time scaling as T^(3/4)

- Hypothesis: #38 White-hole remnants are dark matter ([file](../../hypotheses/038-white-hole-remnants-are-dark-matter.md), [Lean](../../formal/H038.lean))
- Date: 2026-12-15
- Status: REJECTED
- Lean: [038-white-hole-dark-matter-that-will-vanish-later-must-have-been-try2.lean](038-white-hole-dark-matter-that-will-vanish-later-must-have-been-try2.lean)

## Result

Follow the dark matter that exists today. Let time run from the formation of the primordial holes, which is how the frozen statement compares evaporation times with the cosmic age. Let t_P be the Planck time. All densities are per unit volume of the present universe.

- **Survivors, A(T):** the density of today's white-hole remnants whose white-hole phase has not ended by time T.
- **Early stock, B(s):** the density of today's remnants that had already formed, meaning their parent hole had finished evaporating, by time s.

**Claim.** Take any s ≥ 0 and any T with (T/t_P)³ ≤ (s/(5120π t_P))⁴. Equivalently, for T ≥ 0, s ≥ 5120π t_P (T/t_P)^(3/4). Then:

1. ρ_DM − (ρ_other + A(T)) ≤ B(s). All dark matter missing at time T, with the other components held fixed, was already in remnant form by time s.
2. A(T) + B(s) > 0. The statement is never empty: some remnant dark matter either survives to T or was in place by s.

The bound links two histories of dark matter, its birth curve and its loss curve. The masses of the parent holes do not appear in it. It holds for any mixture of species.

**Numbers** (t_P = 5.4×10⁻⁴⁴ s, cosmic age 13.8 Gyr):

- **Losses over the next 13.8 billion years.** Here T is twice the present age, which gives s ≈ 7×10⁶ s. Any white-hole dark matter that disappears in that period was already formed within about 81 days of the start.
- **Dark matter formed after recombination.** For s ≈ 380,000 years, the bound gives T ≈ 6×10¹⁸ years. Remnants born later than recombination all last at least about 4×10⁸ present cosmic ages.

So if a share of dark matter were found to form late and also to disappear on a timescale of billions of years, that share could not be white-hole remnants of this kind.

## How it follows from the hypothesis

1. **Two clocks for one object.** Write x = m₀/m_P. A remnant is born at F = 5120π t_P x³, by Hawking evaporation. By the white-hole lifetime law it dies at D ≥ F + t_P x⁴.
2. **Death by T bounds the parent mass.** If D ≤ T, then t_P x⁴ ≤ T, so x⁴ ≤ T/t_P.
3. **Eliminate the mass.** Cubing gives (x³)⁴ = (x⁴)³ ≤ (T/t_P)³ ≤ (s/(5120π t_P))⁴. Taking fourth roots of nonnegative numbers gives x³ ≤ s/(5120π t_P), so F ≤ s. This is the lemma `clock`.
4. **Sort the population.** Each of today's remnants either outlives T, and is counted in A(T), or is dead by T, and by step 3 is counted in B(s). Summing over species gives ρ_rem ≤ A(T) + B(s). This is the lemma `remnant_split`.
5. **Use the dark-matter budget.** The hypothesis says ρ_DM = ρ_rem + ρ_other, which turns step 4 into claim 1.
6. **Non-emptiness.** Remnants are a nonzero share of dark matter, so ρ_rem > 0. With step 4 this gives claim 2.

## Why the hypothesis is needed

The essential input is the white-hole lifetime law, with lifetime at least t_P (m₀/m_P)⁴. Hawking evaporation alone fixes when a remnant is born and says nothing about when it dies. A generic Planck-mass relic with some other lifetime need not obey the bound.

The counterexample `wFlat` isolates this. It is the world `wYes` with one change: the white holes live 2×10²³ t_P instead of 10²⁵ t_P. The holes still evaporate into Planck-mass, dark, large-interior white holes that survive until today and make up all the dark matter. Only the lifetime law fails, since it would require at least 10²⁴ t_P.

Take T = 3×10²³ t_P and s = 5120π · 5×10¹⁷ t_P. These satisfy the condition on s and T. Every remnant is dead by T, yet none had formed by s. All the dark matter is lost and none of it was early, so the Result fails.

```lean
/-- Species `i` is present today as white-hole remnants: its holes have
evaporated, became white holes, and those white holes still exist. -/
def World.remnantToday (w : World) (i : ℕ) : Prop :=
  w.evaporated i ∧ w.fate i = EndState.whiteHole ∧
    w.tUniv < w.evapTime i + w.remLife i

open Classical in
/-- Density (per unit volume of the present universe) of today's remnants
whose white-hole phase has not ended by time `T`. -/
def World.aliveAt (w : World) (T : ℝ) : ℝ :=
  ∑ i ∈ Finset.range w.n,
    if w.remnantToday i ∧ T < w.evapTime i + w.remLife i
    then w.numDens i * w.remMass i else 0

open Classical in
/-- Density (per unit volume of the present universe) of today's remnants
that had already formed by time `s`. -/
def World.bornBy (w : World) (s : ℝ) : ℝ :=
  ∑ i ∈ Finset.range w.n,
    if w.remnantToday i ∧ w.evapTime i ≤ s
    then w.numDens i * w.remMass i else 0

/-- If `s` is at least `5120 π t_P (T/t_P)^(3/4)`, written here without
fractional powers, then all dark matter missing at time `T` was already in
remnant form by time `s`, and the remnants concerned are not an empty set. -/
def Result (w : World) : Prop :=
  ∀ s T : ℝ, 0 ≤ s →
    (T / w.tP) ^ 3 ≤ (s / (5120 * Real.pi * w.tP)) ^ 4 →
      w.rhoDM - (w.rhoOther + w.aliveAt T) ≤ w.bornBy s ∧
      0 < w.aliveAt T + w.bornBy s
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:

**Recommendation: do not keep.** It is the assumed lifetime law rewritten in terms of birth time, and the prose claims more than Lean states.

**MATCH**
- **What Lean says.** Result compares two total densities: ρ_DM − ρ_other − A(T) ≤ B(s), and A(T) + B(s) > 0. It does not say that the remnants lost by T are the ones born by s.
- **What the English says.** "All dark matter missing at time T… was already in remnant form by time s", and the headline "dark matter that will vanish later must have been born early". These are claims about which objects are lost, and they are strictly stronger.
- **Countermodel (worked by hand, not run in Lean).** Use Planck units with ρ_other = 0, t_now = 1.8×10³⁴, and two species of density 1 each.
  - Species A has x = 10⁶, is born at about 1.6×10²², and dies after 10⁴¹.
  - Species B has x = 10¹⁰, is born at about 1.6×10³⁴, and dies at 2×10³⁴. This violates the lifetime law.
  - Result holds for every allowed s and T. When B is lost, the early stock of A (density 1) covers the missing density of 1. B's later birth brings B(s) to 2 before A can be lost.
  - Yet all the dark matter lost at 2×10³⁴ was born late, at 1.6×10³⁴. For T = 2×10³⁴ the threshold is only s ≈ 9×10²⁹. So the English sentence is false while Result is true.
- **Other overreach.** These statements are also per-object claims. They follow from the lemma `clock` plus the hypothesis, not from Result:
  - "Any white-hole dark matter that disappears in that period was already formed within about 81 days."
  - "Remnants born later than recombination all last at least about 4×10⁸ present cosmic ages."
  - The closing claim that a late-forming, soon-vanishing share could not be such remnants.
- **The numbers are fine.** I get s ≈ 7×10⁶ s (81 days) and T ≈ 5.7×10¹⁸ yr, matching the text.

**FROM_WILD**
- **In its favour.** The lifetime law τ ≥ t_P x⁴ is a real input. Hawking evaporation alone does not give Result, and `wFlat` shows this correctly.
- **It is a restatement.** The proof puts x³ = F/(5120π t_P) into the assumed bound τ ≥ t_P x⁴ and sums over species. For a single species of nonzero density, take s up to the birth time F. Result then forces death time ≥ t_P x⁴, which is the assumed lifetime law up to the added evaporation time F.
- **The rest is bookkeeping.**
  - The dark-matter budget only renames ρ_rem as ρ_DM − ρ_other.
  - The 1% share is used only to get "> 0".
  - Planck-scale mass matters at most for positivity.
  - Interior volume, zero cross-section and the information story are unused.
  - The white-hole fate is already built into `remnantToday`.
- **Not specific to white holes.** Any relic with lifetime ≥ t_P x⁴ gives the same inequality, whatever it is.

**NOVELTY**
- **Searches.** I searched for white-hole remnant lifetime m⁴ against evaporation time m³ and formation time; for T^(3/4) or t^(4/3) relations; and for late or post-recombination formation with the mass window. I found no explicit mass-eliminated relation and no density inequality of this form. These were web searches plus tool-extracted readings of a few papers, not an exhaustive review.
- **The ingredients are all known, and the step from them is one line of algebra.**
  - Rovelli and Vidotto give τ_BH ~ m³, τ_WH ~ m⁴, and the window m³ < T_H ≤ m⁴ for remnants that exist today: https://arxiv.org/abs/1805.03872 (same scalings in https://arxiv.org/abs/1804.04147)
  - Barrau et al. use the same two scalings. They also give the closest formation-versus-lifetime condition I found, t_H − t_i < τ: https://arxiv.org/abs/2101.01949
  - A later review repeats the window: https://arxiv.org/abs/2407.09584
- **The M⁴ law is disputed.** Newer papers argue for or use M⁵: https://arxiv.org/abs/2504.05492 and https://arxiv.org/abs/2610.31226. The lower bound would survive that, but it would no longer be the natural or sharp one.
