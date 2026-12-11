# Under mirror dark matter, the average dark-matter particle mass lies inside the visible mass range

- Hypothesis: #81 A mirror universe shares our space ([file](../../hypotheses/081-a-mirror-universe-shares-our-space.md), [Lean](../../formal/H081.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [081-under-mirror-dark-matter-the-average-dark-matter-particle-ma-try2.lean](081-under-mirror-dark-matter-the-average-dark-matter-particle-ma-try2.lean)

## Result
Weight each dark (non-ordinary) species by its cosmological abundance and add up abundance × mass. If every visible particle has mass at most M, this total is at most M·ρ_DM. If every visible particle has mass at least m, the total is at least m·ρ_DM. Dividing by ρ_DM gives the abundance-weighted mean mass of a dark-matter particle. That mean must lie between the lightest and the heaviest visible particle masses.

This bound covers all dark matter, not just some of it. It rules out any amount of dark matter at a new mass scale. It does not require every dark species to be a twin. Non-twin dark species are allowed to exist, but they cannot change the mass budget.

## How it follows from the hypothesis
1. Let D be the set of non-ordinary species and I = σ(ordinary) the set of twins. The hypothesis puts every twin in D, so I ⊆ D.
2. σ is injective on the ordinary species. So the total abundance over I equals the sum of abundance(σ p) over the ordinary species p. The hypothesis sets that sum equal to ρ_DM.
3. The definition of dark matter (`dm_def`) also sets the total abundance over D equal to ρ_DM. Split D into I and D \ I. The total abundance over D \ I must then be 0.
4. Abundances are non-negative, so every non-twin dark species has zero abundance.
5. So every dark species has zero abundance, or it is a twin σ p, and then its mass equals the mass of the ordinary particle p.
6. Take each dark species q on its own. In either case of step 5, abundance(q)·mass(q) lies between abundance(q)·m and abundance(q)·M. Summing over D and using `dm_def` again gives m·ρ_DM ≤ Σ abundance·mass ≤ M·ρ_DM.

## Why the hypothesis is needed
The world in `needs` has one visible species of mass 1 and one dark species of mass 2 carrying all of the dark matter (ρ_DM = 1). Every visible mass is at most 1, but Σ abundance·mass = 2 > 1·ρ_DM. Nothing in the bare `World` structure links dark masses to visible ones. The link comes only from the twin map together with the requirement that twins carry all of ρ_DM. That combination forces the non-twin abundance to zero.

```lean
/-- Mass budget of dark matter: if all visible particles have mass in `[m, M]`, then the
abundance-weighted dark mass density lies in `[m * ρ_DM, M * ρ_DM]`, i.e. the mean
dark-matter particle mass lies within the visible mass range. -/
def Result (w : World) : Prop :=
  (∀ M : ℝ, (∀ p ∈ w.ordinary, w.mass p ≤ M) →
      ∑ q ∈ w.species \ w.ordinary, w.abundance q * w.mass q ≤ M * w.dmDensity) ∧
  (∀ m : ℝ, (∀ p ∈ w.ordinary, m ≤ w.mass p) →
      m * w.dmDensity ≤ ∑ q ∈ w.species \ w.ordinary, w.abundance q * w.mass q)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The core of the English does match `Result`. `Result` gives two inequalities, m·ρ_DM ≤ Σ_D abundance·mass ≤ M·ρ_DM. Since `dm_pos` holds, dividing by ρ_DM gives the mean dark-matter mass in [m, M]. But the English then claims more than `Result` says. It says the result "rules out any amount of dark matter at a new mass scale" and that non-twin species "cannot change the mass budget." `Result` only bounds an abundance-weighted average. It allows a dark species with mass 10M and positive abundance, as long as lighter species balance the average. That stronger per-species claim only comes from the hypothesis through steps 4–5 of the proof sketch. It is not in `Result`. The headline "under mirror dark matter" is also not part of `Result`, which has no hypothesis in it. Because the English promises more than the statement, this is a NO.
- **FROM_WILD.** The proof only uses two clauses that were written into `Hypothesis`: twins have the same mass as their partners (`mass (σ p) = mass p`), and twin abundance adds up to all of ρ_DM. Together with `dm_def` and non-negative abundances, this is just a convex-combination fact: an average of values that lie in [m, M] also lies in [m, M]. The physically wild parts ,  mirror forces, twins blind to ordinary forces, twins carrying the same charges under mirror forces ,  are never used. So the result is the modelling assumption "dark matter = copies of visible particles with the same masses" plus averaging. It is a restatement, not a consequence. The assumption is also stricter than the physics. In mirror models, mirror masses scale with the ratio of the two sectors' electroweak VEVs. Equal masses is only the special case where that ratio is 1, and asymmetric models such as Berezhiani's do not assume it. Mirror nucleosynthesis also leaves the dark matter mostly mirror helium, about 3.7 GeV, rather than a copy of the visible abundance mix. So the "budget" adds nothing physical.
- **NOVELTY.** That mirror dark matter is made of particles with Standard Model masses, such as mirror H and mirror He (He′ ≈ 3.73 GeV), is standard in the mirror-matter literature. The mean-mass bound is an immediate corollary of that. Search: "mirror dark matter particles same masses as ordinary … Foot".
  - [Foot, mirror He in CRESST-III, arXiv:1807.07221](https://arxiv.org/pdf/1807.07221)
  - [Primordial He′ abundance, arXiv:1003.0880](https://www.arxiv.org/abs/1003.0880)
  - [Spheroidal halos and mirror dark matter, astro-ph/0407522](https://arxiv.org/pdf/astro-ph/0407522)
  - [astro-ph/0403043](https://ar5iv.labs.arxiv.org/html/astro-ph/0403043)
- **Verdict:** not worth keeping. The result is a tautology that comes from the equal-mass clause through averaging, and the English oversells it.
