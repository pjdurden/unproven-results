# A dipole in α gives every perpendicular triad of sightlines the same nonzero total antipodal asymmetry

- Hypothesis: #31 Constants of nature vary across space ([file](../../hypotheses/031-constants-of-nature-vary-across-space.md), [Lean](../../formal/H031.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [031-a-dipole-in-gives-every-perpendicular-triad-of-sightlines-th-try2.lean](031-a-dipole-in-gives-every-perpendicular-triad-of-sightlines-th-try2.lean)

## Result

For a sky direction n, define the antipodal asymmetry of the fine-structure constant as D(n) = α(n) − α(−n). This is what an observer measures by comparing absorbers in one direction with absorbers in the exactly opposite direction.

The Result says there is a number K > 0 with two properties:

1. **Frame independence.** Pick any three mutually perpendicular unit directions n, m, p. Then D(n)² + D(m)² + D(p)² = K. The value is the same for every such triad, however it is oriented on the sky.
2. **Full contrast.** Some single direction n has D(n)² = K. So the total over any triad equals the square of the largest pole-to-pole contrast.

Two observational consequences follow:

- No choice of three perpendicular survey axes can miss the anisotropy, because their total is always K > 0.
- Observers using different, arbitrarily rotated triads must all get the same number. This check does not need the dipole axis, and it does not need the monopole value α₀.

## How it follows from the hypothesis

1. **Antipodal asymmetry is linear in direction.** If n is a unit vector, so is −n, and (−n)·d = −(n·d). The dipole form then gives D(n) = α₀(1 + A n·d) − α₀(1 − A n·d) = 2α₀A (n·d). (Lean: `key`.)
2. **Parseval identity for an arbitrary perpendicular triad.** If n, m, p are orthonormal and d is a unit vector, then (n·d)² + (m·d)² + (p·d)² = 1. Here only the rows of the 3×3 matrix with rows n, m, p are known to be orthonormal, so the proof goes in three steps:
   - Let P = MᵀM. Expanding gives the exact identity Σⱼₖ (δⱼₖ − Pⱼₖ)² = Σ over the rows of (|r|² − 1)² + 2 Σ over pairs of rows (r·s)². This is a combination of the orthonormality relations, so the sum is 0. (Lean: `hs`, by `linear_combination`.)
   - A sum of real squares that equals zero has every term zero, so P = I. (Lean: `six_sq`.)
   - Therefore Σ (row·d)² = dᵀPd = |d|² = 1. (Lean: the final `linear_combination` in `parseval_coords`, then `parseval3`.)
3. **Frame independence.** Combining steps 1 and 2: D(n)² + D(m)² + D(p)² = (2α₀A)²[(n·d)² + (m·d)² + (p·d)²] = (2α₀A)².
4. **Positivity.** α₀ > 0 and A ≠ 0, so K = (2α₀A)² > 0.
5. **Full contrast.** At n = d, D(d) = 2α₀A (d·d) = 2α₀A, so D(d)² = K.

## Why the hypothesis is needed

In a world where α is the same in every direction, D is identically zero. Then the sum over the standard perpendicular triad is 0, so no K > 0 can exist and the Result fails. This is theorem `needs`.

The hypothesis does two separate jobs. The dipole form (the asymmetry is linear in n·d) is what makes the triad sum independent of orientation, through Parseval. The nonzero amplitude A is what makes that sum positive.

```lean
/-- Antipodal asymmetry of α along sightline `n`: the value in direction `n`
minus the value in the opposite direction. -/
def skyAsym (w : World) (n : Fin 3 → ℝ) : ℝ := w.alpha n - w.alpha (-n)

/-- Every triad of mutually perpendicular sightlines gives the same positive total
squared antipodal asymmetry, and that total equals the squared asymmetry seen along
some single sightline. -/
def Result (w : World) : Prop :=
  ∃ K : ℝ, 0 < K ∧
    (∀ n m p : Fin 3 → ℝ, IsUnit3 n → IsUnit3 m → IsUnit3 p →
      dot n m = 0 → dot n p = 0 → dot m p = 0 →
      skyAsym w n ^ 2 + skyAsym w m ^ 2 + skyAsym w p ^ 2 = K) ∧
    (∃ n : Fin 3 → ℝ, IsUnit3 n ∧ skyAsym w n ^ 2 = K)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English says what Result says: a positive K, the same triad sum for every perpendicular triad, and one direction where D² = K. It also calls K the square of the largest contrast, which Result does not state. That extra claim still follows from Result: any unit n is part of some perpendicular triad, so D(n)² ≤ K. The "observational consequences" paragraph just restates the definition and adds nothing. So it does not claim more than Result.
- **From the wild part: no.** The hypothesis only sets α(n) = α₀(1 + A n·d). Then D(n) = α(n) − α(−n) = 2α₀A(n·d), so D is just the component of the fixed vector v = 2α₀A·d along n.
  - The triad result is the textbook identity |v|² = Σ(v·eᵢ)² for any orthonormal basis.
  - "Some direction has D² = K" is just taking n = d.
  - The only physics used is that A ≠ 0, which gives K > 0. That nonzero amplitude is assumed in the hypothesis itself.
  - So Result says nothing about whether α actually varies. It is the rotational invariance of an l=1 vector's length, applied to a function that was assumed to be a dipole. Any dipole field (the CMB dipole, a magnetic dipole, a gradient) has the same property. This is a restatement of the hypothesis plus known math.
  - The `needs` theorem only shows that isotropic α gives K = 0, which is obvious.
- **Novelty.** This is standard linear algebra: Parseval, or in spherical-harmonic terms the l=1 power C₁ ∝ |v|² being rotation-invariant. In the α-dipole literature, Webb et al. and later work already treat the dipole as amplitude B times cos θ, where B is a frame-independent vector norm. My search found no paper that states the triad identity as a result, because it is trivial. The underlying math is well known.
- **Verdict:** not worth keeping. It is decorative use of the wild hypothesis wrapped around a basic geometric fact.

Sources:
- [Webb et al. 2010, arXiv:1008.3907](https://arxiv.org/abs/1008.3907)
- [Updated constraints on spatial variations of α (arXiv:1603.04498)](https://arxiv.org/pdf/1603.04498)
- [Stability of fundamental couplings: a global analysis (arXiv:1701.08724)](https://arxiv.org/pdf/1701.08724)
- [Fine structure constant review (arXiv:2506.18328)](https://arxiv.org/pdf/2506.18328)
- [Status of varying constants review (arXiv:1709.02923)](https://arxiv.org/pdf/1709.02923)
