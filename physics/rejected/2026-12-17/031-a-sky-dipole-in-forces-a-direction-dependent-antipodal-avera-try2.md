# A sky dipole in α forces a direction-dependent antipodal average in atomic binding energies

- Hypothesis: #31 Constants of nature vary across space ([file](../../hypotheses/031-constants-of-nature-vary-across-space.md), [Lean](../../formal/H031.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [031-a-sky-dipole-in-forces-a-direction-dependent-antipodal-avera-try2.lean](031-a-sky-dipole-in-forces-a-direction-dependent-antipodal-avera-try2.lean)

## Result
Hold c, ħ and ε₀ fixed and let the elementary charge e(n) be the one implied by α(n) in sky direction n. The hydrogen Rydberg energy per unit electron mass is then e(n)⁴ / (32 π² ε₀² ħ²). Under the hypothesis, its average over two opposite sky directions, (R(n) + R(−n))/2, changes with the axis you pick. So a pure dipole in α creates real anisotropy in the energy scale that sets chemistry, and that anisotropy survives averaging over opposite sides of the sky. The same average applied to α itself shows no anisotropy at all. The leftover part in R is an ℓ = 2 (quadrupole) term of size α₀²A²c²(n·d)². It comes from the dipole α₀(1 + A n·d) being squared on its way into atomic energies.

## How it follows from the hypothesis
1. For a unit direction n, the expression under the square root in `charge` is 4π ε₀ ħ c α(n). It is positive because α(n) > 0, so e(n)² = 4π ε₀ ħ c α(n).
2. So e(n)⁴ = (4π ε₀ ħ c α(n))². Dividing by 32 π² ε₀² ħ² gives R(n) = c² α(n)² / 2, the familiar Rydberg energy α² m c²/2 per unit mass (`binding_eq`).
3. If n is a unit vector, so is −n (`unit_neg`), and (−n)·d = −(n·d) (`dot_neg_left`).
4. Write x = n·d. Then R(n) + R(−n) = (c²α₀²/2)[(1+Ax)² + (1−Ax)²] = c²α₀²(1 + A²x²).
5. Pick n = d, so x = 1. Then pick m among the three coordinate axes with (m·d)² ≠ 1. Such an axis exists: if all three d_i² equalled 1, then |d|² would be 3, not 1.
6. The two antipodal sums differ by c²α₀²A²(1 − (m·d)²). This is nonzero because c > 0, α₀ > 0, A ≠ 0 and (m·d)² ≠ 1 (`key`, `main`).

## Why the hypothesis is needed
Take a world where α equals 1/137 in every direction, so constants of nature do not vary. Then e(n) and the Rydberg scale are the same everywhere, every antipodal sum is identical, and Result fails (`needs`). What makes Result true is the spatial variation of α: a nonzero dipole A, carried through the physics chain α → e² → e⁴ → atomic binding energy.

```lean
/-- Rydberg (atomic binding) energy per unit electron mass implied in direction `n`,
R = e⁴ / (32 π² ε₀² ħ²), using the direction-dependent elementary charge. -/
def bindingScale (w : World) (n : Fin 3 → ℝ) : ℝ :=
  w.charge n ^ 4 / (32 * Real.pi ^ 2 * w.eps0 ^ 2 * w.hbar ^ 2)

/-- The antipodal average of the atomic binding scale is not the same along every axis. -/
def Result (w : World) : Prop :=
  ∃ n m : Fin 3 → ℝ, IsUnit3 n ∧ IsUnit3 m ∧
    bindingScale w n + bindingScale w (-n) ≠ bindingScale w m + bindingScale w (-m)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The Lean Result says only this: there are two unit directions n and m whose antipodal sums R(n)+R(−n) and R(m)+R(−m) differ. The English claims several things the Result does not contain:
  - The same antipodal average taken over α itself is isotropic.
  - The leftover part has an explicit ℓ=2 form, c²α₀²A²(n·d)². That is a derivation detail, not part of Result.
  - The anisotropy is "real" in "the energy scale that sets chemistry."

  The English also says it "follows from the hypothesis." In fact it follows from modelling choices in the definitions: c, ħ and ε₀ are held fixed, and all variation in α is assigned to e. Since only dimensionless α is observable, that choice is a convention, not physics. Because the English claims more than the Result, I mark MATCH: NO.
- **From the wild part.** The chain of definitions makes R(n) = c²α(n)²/2 hold by definition, so the "physics chain α → e² → e⁴ → binding energy" adds nothing. The Result then reduces to one fact: if f(x) = α₀(1+Ax) with A ≠ 0, the even part of f², which is α₀²(1+A²x²), is not constant on [−1,1]. That is high-school algebra applied to the hypothesis. The hypothesis is used only to supply a nonzero linear term. Any non-constant α whose square has a non-constant even part would do just as well, so the "dipole" structure doesn't matter. The `needs` counterexample (constant α) shows only that some variation is required, which is trivially true. One more point: the effect is O(A²). With Webb's A ~ 10⁻⁵, the term is ~10⁻¹⁰ and physically negligible next to the O(A) dipole in R, which is the obvious consequence. Treating the antipodal average as a meaningful observable is a framing artifact.
- **Novelty.** Squaring a dipole produces monopole plus quadrupole terms. This is a standard result in spherical harmonics (products of Y₁ give Y₀ ⊕ Y₂). It is also standard atomic physics that atomic energy scales go as α²; that is the very basis of the many-multiplet method in Webb et al. itself. I found no paper that presents this as a result, and it is too trivial to need one. I ran one search, "fine-structure constant dipole alpha squared quadrupole Rydberg energy anisotropy antipodal". Nothing relevant came back; the hits were about Rydberg-molecule multipoles: [2602.17511](https://arxiv.org/pdf/2602.17511v1), [2607.07636](https://arxiv.org/abs/2607.07636), [1902.10803](https://arxiv.org/pdf/1902.10803), [1409.2543](https://arxiv.org/pdf/1409.2543), [1904.08372](https://arxiv.org/abs/1904.08372v1). The source of the hypothesis is [arXiv:1008.3907](https://arxiv.org/abs/1008.3907).
- **Verdict.** Don't keep it. The result is a decorated algebraic identity (the square of a linear function has a non-constant even part), dressed in a physics chain that holds by definition. It reaches no physical conclusion that depends on α actually varying across the sky.
