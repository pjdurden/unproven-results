# An α dipole gives the elementary charge one strict maximum direction, with its strict minimum at the exact antipode and an axis-independent antipodal sum of e²

- Hypothesis: #31 Constants of nature vary across space ([file](../../hypotheses/031-constants-of-nature-vary-across-space.md), [Lean](../../formal/H031.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [031-an-dipole-gives-the-elementary-charge-one-strict-maximum-dir-try3.lean](031-an-dipole-gives-the-elementary-charge-one-strict-maximum-dir-try3.lean)

## Result
In any World satisfying the hypothesis, there is one sky direction p with these properties:

1. The elementary charge inferred along p, e(p) = √(4π ε₀ ħ c α(p)), is strictly larger than in every other direction. No other sightline ties it.
2. The charge inferred along the exact antipode −p is strictly smaller than in every other direction.
3. For every axis n, e(n)² + e(−n)² is the same number, namely e(p)² + e(−p)². So the Coulomb coupling e², summed over the two ends of any axis, does not depend on the axis.

So all the anisotropy points one way: there is a single "strongest electromagnetism" point on the sky, and the single "weakest" point is exactly opposite it. Even so, every antipodal pair of sightlines adds up to the same total coupling.

## How it follows from the hypothesis
1. Write K = 4π ε₀ ħ c, which is positive. For unit n, α(n) > 0, so e(n)² = K α(n). Also e is strictly increasing in α, because √ is strictly monotone. (`Kpos`, `charge_sq`, `charge_lt_of`)
2. For unit vectors, |n − d|² = 2 − 2 n·d. This gives n·d < 1 whenever n ≠ d, because if n·d ≥ 1 then all three squared component differences vanish and n = d. Applying this to −d gives n·d > −1 whenever n ≠ −d. (`dot_lt_one`, `neg_one_lt_dot`)
3. The hypothesis gives α(n) = α₀(1 + A n·d) with A ≠ 0. Split on the sign of A. If A > 0, take p = d. If A < 0, take p = −d.
4. For n ≠ p, α(n) < α(p): the gap is α₀|A|(1 ∓ n·d), which is strictly positive by step 2. Step 1 turns this into a strict inequality for e. The same argument at the other end gives the strict minimum at −p. Here A ≠ 0 is what makes the inequalities strict.
5. Since (−n)·d = −(n·d), α(n) + α(−n) = 2α₀ for every unit n. With step 1, e(n)² + e(−n)² = 2Kα₀, the same for every axis, and in particular equal to the value on the p axis.

## Why the hypothesis is needed
In a World with constant α, every direction gives the same charge. So no direction can be a strict maximum: −p ≠ p is another unit direction with the same charge, and clause 1 fails (`needs`). An α with arbitrary direction dependence, such as a quadrupole-like pattern, would have antipodal maxima or no axis-independent antipodal sum. The exact dipole form with nonzero amplitude is what gives one isolated extreme direction with its opposite extreme exactly antipodal.

```lean
/-- The elementary charge has a unique strict maximum direction `p`, a unique strict
minimum at the antipode `-p`, and the antipodal sum of `e²` is the same on every axis. -/
def Result (w : World) : Prop :=
  ∃ p : Fin 3 → ℝ, IsUnit3 p ∧
    (∀ n : Fin 3 → ℝ, IsUnit3 n → n ≠ p → w.charge n < w.charge p) ∧
    (∀ n : Fin 3 → ℝ, IsUnit3 n → n ≠ -p → w.charge (-p) < w.charge n) ∧
    (∀ n : Fin 3 → ℝ, IsUnit3 n →
      w.charge n ^ 2 + w.charge (-n) ^ 2 = w.charge p ^ 2 + w.charge (-p) ^ 2)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
**Match.** The English claim states the same three clauses as `Result`: a unique strict maximum at p, a unique strict minimum at −p, and a constant antipodal sum of e². The closing line ("all the anisotropy points one way…") is commentary, but it adds nothing beyond those clauses. One mild overreach is in "Why the hypothesis is needed": it says a quadrupole "would have antipodal maxima or no axis-independent antipodal sum". That is not formalized (only `needs`, the constant-α case, is), but it sits outside the claim itself.

**From wild.** Not satisfied. The proof only uses the hypothesis to plug the dipole formula α(n) = α₀(1 + A n·d) into textbook facts:
- A linear function n ↦ n·d on the unit sphere has its unique maximum at d and its unique minimum at −d. This is Cauchy–Schwarz with the equality case.
- cos(π − θ) = −cos θ, so α(n) + α(−n) = 2α₀ for every n. A pure dipole has zero monopole-free antipodal sum by definition.
- √ is strictly increasing, so the ordering carries over from α to e.

So the result is a restatement of what "dipole with A ≠ 0" means, run through a monotone change of variables. It says nothing about whether α actually varies. Moving the variation from α to e is a modelling choice: the World fixes ε₀, ħ and c and blames all the variation on e. That step is decorative and carries no physics. The constant antipodal sum is just the definition of a pure dipole with no higher multipoles, which the hypothesis assumes outright. Any function of the form a + b·(n·d) on S², whatever its physical meaning, satisfies the Result. Nothing here depends on α, on cosmology, or on whether Webb et al. are right.

**Novelty.** Known. The dipole model Δα/α = A cos Θ + m is the standard fit in Webb et al. 2010 and King et al. 2012. The maximum lies along the dipole axis and the minimum at the antipode, as for any cosine fit. Published fits only give the pole direction (about RA 17.3 h, dec −61°) and don't state the antipode separately, but that follows directly from the cosine form. One standard web search was run.
- [Webb et al. 2010, arXiv:1008.3907](https://ar5iv.arxiv.org/html/1008.3907)
- [King et al. 2012, arXiv:1202.4758](https://arxiv.org/abs/1202.4758)
- [Berengut et al., arXiv:1009.0591](https://arxiv.org/pdf/1009.0591)
- [PRL 107, 191101](https://link.aps.org/doi/10.1103/PhysRevLett.107.191101)
- [Updated constraints, arXiv:1603.04498](https://arxiv.org/pdf/1603.04498)

**Verdict:** don't keep it. It is a correct Lean exercise about the extrema of a linear function on the sphere, dressed up as physics.
