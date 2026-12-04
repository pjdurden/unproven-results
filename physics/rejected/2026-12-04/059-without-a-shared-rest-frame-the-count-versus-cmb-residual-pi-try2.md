# Without a shared rest frame, the count-versus-CMB residual picks out exactly one sky direction and vanishes on the great circle at 90° to it

- Hypothesis: #59 The cosmological principle is false ([file](../../hypotheses/059-the-cosmological-principle-is-false.md), [Lean](../../formal/H059.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [059-without-a-shared-rest-frame-the-count-versus-cmb-residual-pi-try2.lean](059-without-a-shared-rest-frame-the-count-versus-cmb-residual-pi-try2.lean)

## Result
Take the source-count map N(n), divide by the mean count, and subtract the Ellis–Baldwin prediction made from the CMB temperature map T(n). Call what is left the residual:

r(n) = N(n)/n̄ − 1 − (2 + x(1+α)) (T(n)/T₀ − 1).

You can compute r from the two sky maps and the survey's x and α alone. The Result says that if the hypothesis holds, the residual picks out one direction n₀ on the sky and no other:

1. r is strictly larger at n₀ than at any other direction. The maximum is reached at exactly one point.
2. r is zero exactly on the great circle of directions perpendicular to n₀.

So the residual is a pure dipole. Its axis is set by the observed maps alone, and no other feature of the residual singles out a second direction. The converse also holds. If matter and the CMB share a rest frame, the residual is zero everywhere, so no direction is singled out. The Result therefore holds exactly when the two rest frames differ.

## How it follows from the hypothesis
1. (`residual_eq`) The modelling assumptions turn the residual into an inner product: r(m) = K⟨v_Mat − v_CMB, m⟩/c, where K = 2 + x(1+α). The constant terms cancel, the kinematic CMB dipole cancels the part of the count dipole due to v_CMB, and what is left comes from the relative velocity d = v_Mat − v_CMB.
2. (`hK`) K > 0, because x > 0 and α > 0.
3. The hypothesis gives d ≠ 0, so ‖d‖ > 0. Let n₀ = d/‖d‖, which is a point on the celestial sphere.
4. (`key`) For every direction m, ⟨d, m⟩ = ‖d‖ ⟨n₀, m⟩.
5. (`inner_n0_lt`) For a unit vector m ≠ n₀, 0 < ‖m − n₀‖² = 2 − 2⟨n₀, m⟩, so ⟨n₀, m⟩ < 1 = ⟨n₀, n₀⟩.
6. Because K‖d‖/c > 0, steps 4 and 5 give r(m) < r(n₀) for every m ≠ n₀. So the maximum is reached at exactly one point.
7. r(m) = K‖d‖⟨n₀, m⟩/c. None of K, ‖d‖ or 1/c is zero, so r(m) = 0 exactly when ⟨n₀, m⟩ = 0. That is the great circle perpendicular to n₀.

## Why the hypothesis is needed
If v_Mat = v_CMB, step 1 makes the residual zero in every direction. Every point on the sphere has an antipode that is a different point on the sphere (`exists_other`). So for any proposed n there is another direction m with r(m) = r(n), and the maximum is not reached at exactly one point. `reverse` proves this for every World. `needs` applies it to the world with both velocities zero.

```lean
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Observable residual: normalised source counts minus the Ellis–Baldwin prediction
built from the CMB temperature map. -/
def residual (w : World) (n : S2) : ℝ :=
  w.counts n / w.nbar - 1 - (2 + w.x * (1 + w.alpha)) * (w.cmbTemp n / w.T0 - 1)

/-- The residual sky has a unique strict maximum direction `n`, and it vanishes exactly
on the great circle orthogonal to `n`: a pure dipole with a single preferred axis. -/
def Result (w : World) : Prop :=
  ∃ n : S2, (∀ m : S2, m ≠ n → residual w m < residual w n) ∧
    (∀ m : S2, residual w m = 0 ↔ @inner ℝ _ _ (n : E3) (m : E3) = 0)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The headline sentence matches Result: a unique strict maximum at n₀, and a zero set that is exactly the great circle orthogonal to n₀. But the English body claims more than Result states, in three places.
  - "The Result therefore holds exactly when the two rest frames differ." This is an iff. Result is a one-directional predicate, and the converse is the separate theorem `reverse`.
  - "So the residual is a pure dipole." Result's predicate does not imply this. Many functions on S² have a unique maximum and vanish exactly on a great circle without being ⟨n₀,m⟩, for example ⟨n₀,m⟩ + ε⟨n₀,m⟩³. It is a dipole only because of the modelling assumptions, not because of what Result says.
  - "No other feature of the residual singles out a second direction." Result does not state this.
- **FROM_WILD:** The proof is linear algebra on the modelling assumptions.
  - `counts_ellisBaldwin` and `cmb_kinematic` make the residual equal K⟨v_Mat − v_CMB, m⟩/c by definition. The hypothesis is used only as d ≠ 0. After that, the facts that a nonzero linear functional on S² has a unique maximiser and a great-circle zero set are standard.
  - So Result is the hypothesis restated as "the non-kinematic dipole is nonzero". It contains no physics beyond the first-order Ellis–Baldwin formula, which was assumed. It also ignores the clustering dipole, which is the main open question in the real debate. Under this model any measured residual dipole is attributed entirely to frame mismatch by assumption.
- **NOVELTY:** This is exactly the Ellis–Baldwin (1984) test as used by Secrest et al. 2021/2022: subtract the CMB-predicted kinematic dipole [2 + x(1+α)]β from the count dipole and call any remaining dipole evidence of a frame mismatch. It is textbook in this literature.
  - Search: "Ellis Baldwin test quasar number count dipole minus CMB kinematic prediction residual dipole matter CMB rest frame".
- **Verdict:** Not worth keeping.

Sources:
- [The Ellis–Baldwin test (Secrest review, PMC)](https://www.ncbi.nlm.nih.gov/pmc/articles/PMC11821290/)
- [Testing the Cosmological Principle with CatWISE Quasars (arXiv:2212.07733)](https://arxiv.org/pdf/2212.07733)
- [CatWISE2020 Quasar dipole reassessment (arXiv:2511.00822)](https://arxiv.org/abs/2511.00822v1)
- [arXiv:2404.07929](https://arxiv.org/pdf/2404.07929v2)
- [Generalized Ellis–Baldwin formula (arXiv:2602.05700)](https://arxiv.org/html/2602.05700v3)
