# A sky dipole in α has the same nonzero anisotropy power in every orthogonal frame of sightlines

- Hypothesis: #31 Constants of nature vary across space ([file](../../hypotheses/031-constants-of-nature-vary-across-space.md), [Lean](../../formal/H031.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [031-a-sky-dipole-in-has-the-same-nonzero-anisotropy-power-in-eve-try2.lean](031-a-sky-dipole-in-has-the-same-nonzero-anisotropy-power-in-eve-try2.lean)

## Result
Pick any sky direction n. Call half the difference between α measured along n and α measured along the opposite direction −n the antipodal split of n:

s(n) = (α(n) − α(−n)) / 2

If the dipole is real, there is a single positive number D such that every orthonormal triad of sky directions (u, v, x) gives

s(u)² + s(v)² + s(x)² = D.

So a survey can measure α along any three mutually perpendicular axes and their opposites. It always recovers the same total anisotropy, and that total is never zero. No orientation of the axes hides the dipole. In every frame, at least one axis shows a split of size at least √(D/3).

## How it follows from the hypothesis
1. The opposite of a unit direction is also a unit direction: (−n)·(−n) = n·n. Also, (−n)·d = −(n·d).
2. Take the hypothesis's α(n) = α₀(1 + A n·d) and evaluate it at n and at −n. The monopole parts cancel, which leaves s(n) = α₀ A (n·d).
3. For any orthonormal triad (u, v, x), (u·d)² + (v·d)² + (x·d)² = d·d (lemma `parseval3`). To prove this, put u, v, x as the rows of a 3×3 matrix M. Orthonormality says M Mᵀ = 1. So M is invertible with inverse Mᵀ, which gives Mᵀ M = 1: the columns are orthonormal too. Expanding the left side then gives d·d.
4. Since d is a unit vector, the sum of the squared splits equals (α₀A)². This value is the same for every triad. It is positive because α₀ > 0 and A ≠ 0.

## Why the hypothesis is needed
Consider a world where α is the same constant 1/137 in every direction. Every antipodal split is then 0. For the standard frame e₁, e₂, e₃, the sum of squared splits is 0, so no positive D exists. The Result therefore fails in that world (`needs`). Two parts of the hypothesis do the work. The odd dipole term produces the splits, and A ≠ 0 makes D positive. Step 3, the frame-independence, is an argument about orthonormal frames that is not contained in the hypothesis's formula.

```lean
/-- Half the difference of α between direction `n` and its antipode `-n`. -/
def antipodalSplit (w : World) (n : Fin 3 → ℝ) : ℝ := (w.alpha n - w.alpha (-n)) / 2

/-- Three mutually orthogonal unit sky directions. -/
def OrthoFrame (u v x : Fin 3 → ℝ) : Prop :=
  IsUnit3 u ∧ IsUnit3 v ∧ IsUnit3 x ∧ dot u v = 0 ∧ dot u x = 0 ∧ dot v x = 0

/-- There is a positive anisotropy power `D` that every orthonormal frame of sightline
pairs recovers exactly. -/
def Result (w : World) : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ u v x : Fin 3 → ℝ, OrthoFrame u v x →
    antipodalSplit w u ^ 2 + antipodalSplit w v ^ 2 + antipodalSplit w x ^ 2 = D
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English statement says the same thing as `Result`: a positive D that every orthonormal triad recovers through the antipodal splits. It adds two remarks: "at least one axis shows a split ≥ √(D/3)" and "no orientation hides the dipole." Both follow from `Result` in one line (pigeonhole), so they don't overclaim. The "If true" line (equivalence principle must fail, life-friendly regions) belongs to the hypothesis blurb, not to the result, and isn't assessed here.
- **From wild: no.** The hypothesis is only used to plug in its formula. Put α(n) = α₀(1 + A n·d) into s(n) and you get α₀A(n·d). After that, the frame-independence is Parseval/Bessel in ℝ³: Σ(e_i·d)² = |d|² for any orthonormal basis. That is plain linear algebra. Positivity is just A ≠ 0 and α₀ > 0, which the hypothesis assumes. So the Result is the dipole assumption restated: "the dipole has amplitude |α₀A| ≠ 0, and the length of a vector doesn't depend on the basis." Nothing physical about spatially varying constants is used. The same identity holds for any odd ℓ=1 field (CMB dipole, a velocity field), and in any world where α has a nonzero odd dipole part, whatever the physics. The `needs` counterexample (constant α gives D = 0) only shows that a nonzero dipole is required to get a nonzero dipole. That is trivial.
- **Novelty: known.** For real spherical harmonics, the ℓ=1 power C₁ ∝ |dipole vector|² is invariant under rotation. That is standard textbook material in CMB and multipole analysis, and the "orthogonal triad" form is just Parseval in three dimensions. Webb, King et al. already report the α dipole as one amplitude plus a direction, which is the frame-free quantity |α₀A| here. My search found no new physics content in this framing.
- **Verdict:** not worth keeping. It is a decorative use of the hypothesis plus known mathematics.
- Sources:
  - [Webb et al. 2010, arXiv:1008.3907](https://ar5iv.labs.arxiv.org/html/1008.3907)
  - [King et al. 2012, arXiv:1202.4758](https://arxiv.org/abs/1202.4758)
  - [SN Ia test of the dipole model, arXiv:1412.3418](https://arxiv.org/pdf/1412.3418)
