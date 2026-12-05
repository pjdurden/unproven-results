# A sky dipole in α gives the same nonzero total forward-backward asymmetry for every orthogonal triad of sightlines

- Hypothesis: #31 Constants of nature vary across space ([file](../../hypotheses/031-constants-of-nature-vary-across-space.md), [Lean](../../formal/H031.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [031-a-sky-dipole-in-gives-the-same-nonzero-total-forward-backwar-try2.lean](031-a-sky-dipole-in-gives-the-same-nonzero-total-forward-backwar-try2.lean)

## Result
Pick any three mutually perpendicular sky directions u, v and x. For each direction, measure α looking forward and looking backward, and take the difference. Then add the squares of the three differences:

(α(u) − α(−u))² + (α(v) − α(−v))² + (α(x) − α(−x))²

This sum is a single positive number C. Rotating the triad to any other orientation on the sky leaves it unchanged.

So the choice of survey axes does not matter: the total squared asymmetry is always the same. One sightline can miss the variation in α completely, because every direction on the dipole equator has α(n) = α(−n). Three perpendicular sightlines can never all miss it, and together they always pick up the same total.

## How it follows from the hypothesis
1. **Opposite directions.** If n is a unit vector, then so is −n, and (−n)·d = −(n·d).
2. **Each axis gives a fixed multiple of its cosine.** For a dipole, α(n) − α(−n) = α₀(1 + A n·d) − α₀(1 − A n·d) = 2α₀A (n·d). Squaring and summing over the triad gives 4α₀²A² Σ (nᵢ·d)².
3. **Rows to columns.** Put u, v and x as the rows of a 3×3 matrix M. Because the triad is orthonormal, M Mᵀ = 1. For a square matrix, a right inverse is also a left inverse (via `Matrix.invertibleOfRightInverse`), so MᵀM = 1. This means the columns of M are orthonormal too. The argument needs this step because the triad spans all of space.
4. **Sum of squared projections equals |d|².** The six independent entries of MᵀM = 1 combine to give (u·d)² + (v·d)² + (x·d)² = d·d. This is Parseval's identity for the triad.
5. **Conclusion.** Since d is a unit vector, the sum in step 2 equals 4α₀²A². This value does not depend on the triad. It is strictly positive because α₀ > 0 and A ≠ 0.

## Why the hypothesis is needed
Suppose α is the same in every direction. Then every forward-backward difference is zero, and the sum is 0 for every triad, so no positive C exists. The theorem `needs` checks this using the coordinate axes as the triad.

The dipole form does real work in the proof. Each forward-backward difference must be linear in the cosine to the dipole axis. Only then do the orthogonality relations in step 4 remove the triad from the answer. The condition A ≠ 0 is what makes C nonzero.

```lean
/-- Three mutually perpendicular unit sky directions. -/
def IsFrame (u v x : Fin 3 → ℝ) : Prop :=
  IsUnit3 u ∧ IsUnit3 v ∧ IsUnit3 x ∧ dot u v = 0 ∧ dot u x = 0 ∧ dot v x = 0

/-- The summed squared forward/backward asymmetry of α over any orthogonal triad of
sightlines is one and the same positive number, whatever the triad. -/
def Result (w : World) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ u v x : Fin 3 → ℝ, IsFrame u v x →
    (w.alpha u - w.alpha (-u)) ^ 2 + (w.alpha v - w.alpha (-v)) ^ 2
      + (w.alpha x - w.alpha (-x)) ^ 2 = C
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English headline says there is one positive C that is the same for every orthonormal triad. That is exactly `Result`. The extra remarks in the English are correct consequences, not stronger claims: equator sightlines see α(n)=α(−n), and three perpendicular sightlines can't all miss the dipole. The English cites a theorem `needs` that isn't in the code shown, but the claim itself doesn't overreach.
- **FROM_WILD.** The answer is NO. Once you assume α(n)=α₀(1+A n·d), its odd part α(n)−α(−n)=2α₀A(n·d) is just a linear functional. The result is then Parseval's identity: for an orthonormal triad, (u·d)²+(v·d)²+(x·d)²=|d|²=1. That is standard linear algebra.
  - The physical claim (α really varies across the sky, Webb et al.) does no work beyond the modelling form. It only supplies A≠0, which makes C>0.
  - The same theorem holds for any function on the sphere of the form "constant plus nonzero linear term". It says nothing specific about α, chemistry or the equivalence principle.
  - In effect it restates a known fact: the dipole power (the ℓ=1 multipole, C₁ = Σ|a₁m|²) does not change under rotation. Here that fact is applied to a dipole that was put in by hand. So it is a restatement or special case of the hypothesis's own form.
- **NOVELTY.** Parseval's identity and the rotation-invariance of multipole power are textbook results. Applying them to a dipole is routine in CMB and anisotropy analysis. My search found no paper stating this triad formulation for α specifically, but it is a trivial instance of known mathematics, not a new result. Search: "dipole amplitude rotationally invariant sum of squares orthogonal axes Parseval fine-structure constant dipole Webb". It returned only the standard dipole literature:
  - [arXiv:1008.3907](https://ar5iv.arxiv.org/html/1008.3907): the original Webb et al. dipole paper.
  - [arXiv:1202.4758](https://arxiv.org/abs/1202.4758): the later Webb/King dipole fit.
  - [arXiv:1603.04498](https://arxiv.org/pdf/1603.04498): updated constraints, amplitude about 8–9 ppm.
  - [arXiv:2203.02781](https://arxiv.org/pdf/2203.02781): finds that dedicated measurements alone show no preference for a dipole, with an upper limit of about 3 ppm.
  - [arXiv:1709.02923](https://arxiv.org/pdf/1709.02923): review of varying-constants physics and searches.
- **Verdict:** not worth keeping. It is correct, but it is linear-algebra bookkeeping on an assumed model form.
