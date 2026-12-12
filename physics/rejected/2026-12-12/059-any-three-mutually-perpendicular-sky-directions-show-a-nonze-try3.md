# Any three mutually perpendicular sky directions show a nonzero Ellis–Baldwin residual for every observer

- Hypothesis: #59 The cosmological principle is false ([file](../../hypotheses/059-the-cosmological-principle-is-false.md), [Lean](../../formal/H059.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [059-any-three-mutually-perpendicular-sky-directions-show-a-nonze-try3.lean](059-any-three-mutually-perpendicular-sky-directions-show-a-nonze-try3.lean)

## Result
Define the Ellis–Baldwin consistency residual along a direction n, as measured by an observer with any extra velocity δ:

r(n) = (N(n)/n̄ − 1) − D·(T(n)/T₀ − 1), with D = 2 + x(1+α).

N(n) and T(n) are the source counts and the CMB temperature that this observer sees. If matter and radiation share a rest frame, the counts and the CMB are linked by the kinematic relation and r vanishes over the whole sky.

The result: take any observer velocity δ and any three mutually perpendicular directions n₁, n₂, n₃ on the sky. Then at least one of r(n₁), r(n₂), r(n₃) is nonzero. A survey with no blind spots does not need the full sky. Three orthogonal pointings are enough to detect the violation, whatever their orientation and whatever the observer's motion.

## How it follows from the hypothesis
1. **The residual is the same in every frame.** Put the kinematic CMB dipole and the Ellis–Baldwin count dipole into r. The observer's own velocity δ cancels, which leaves r(n) = D·⟨v_Mat − v_CMB, n⟩/c (lemma `residual_eq`). So r measures only the difference between the two rest frames, never the observer's motion.
2. **Removing the factors.** D > 0 because x, α > 0, and c > 0. So r(nᵢ) = 0 holds exactly when ⟨v_Mat − v_CMB, nᵢ⟩ = 0.
3. **An orthogonal triad spans space.** Three mutually orthogonal unit vectors are orthonormal, so they are linearly independent. In 3-dimensional space that makes them a basis. Write u in this basis. If u is orthogonal to all three vectors, then ⟨u,u⟩ = Σ cᵢ⟨u,nᵢ⟩ = 0, so u = 0 (lemma `eq_zero_of_orth_triad`).
4. **Contradiction.** Suppose every r(nᵢ) vanished. Steps 2 and 3 would give v_Mat − v_CMB = 0, which contradicts the hypothesis v_Mat ≠ v_CMB.

## Why the hypothesis is needed
Take the world with v_Mat = v_CMB = 0. The residual vanishes in every direction, so the coordinate triad e₁, e₂, e₃ sees r = 0 everywhere and Result fails (`needs`). More generally, if v_Mat = v_CMB, step 1 makes r vanish identically for every observer and every triad. So Result also implies the hypothesis (`reverse`).

```lean
/-- The Ellis–Baldwin amplification factor `2 + x(1+α)`. -/
def ebAmp (w : World) : ℝ := 2 + w.x * (1 + w.alpha)

/-- CMB temperature seen by an observer with an extra velocity `δ` (first order Doppler). -/
def boostedTemp (w : World) (δ : EuclideanSpace ℝ (Fin 3)) (n : S2) : ℝ :=
  w.cmbTemp n + w.T0 * @inner ℝ _ _ δ (n : EuclideanSpace ℝ (Fin 3)) / w.c

/-- Source counts seen by an observer with an extra velocity `δ` (first order Ellis–Baldwin). -/
def boostedCounts (w : World) (δ : EuclideanSpace ℝ (Fin 3)) (n : S2) : ℝ :=
  w.counts n + w.nbar * ebAmp w * @inner ℝ _ _ δ (n : EuclideanSpace ℝ (Fin 3)) / w.c

/-- Ellis–Baldwin consistency residual along `n` for the boosted observer:
fractional count fluctuation minus `D` times fractional temperature fluctuation. -/
def ebResidual (w : World) (δ : EuclideanSpace ℝ (Fin 3)) (n : S2) : ℝ :=
  (boostedCounts w δ n / w.nbar - 1) - ebAmp w * (boostedTemp w δ n / w.T0 - 1)

/-- For every observer velocity and every triad of mutually perpendicular sky directions,
the Ellis–Baldwin residual is nonzero along at least one direction of the triad. -/
def Result (w : World) : Prop :=
  ∀ δ : EuclideanSpace ℝ (Fin 3), ∀ n : Fin 3 → S2,
    (∀ i j, i ≠ j →
      @inner ℝ _ _ (n i : EuclideanSpace ℝ (Fin 3)) (n j : EuclideanSpace ℝ (Fin 3)) = 0) →
    ∃ i, ebResidual w δ (n i) ≠ 0
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**1. Match.** The English headline and steps say what `Result` says: for every δ and every orthonormal triad, some residual is nonzero. Two remarks in the English go further than `Result`, but they are commentary, not part of the claim:
- "A survey with no blind spots does not need the full sky" is not formalized.
- Everything is first order in v/c. The model is exact linear Doppler and Ellis–Baldwin dipoles, with no clustering, no shot noise, no masks and no estimation from data. So "detect the violation" means the noiseless model residual is nonzero, not that an actual survey would detect it.

That is acceptable, so the answer is YES, with the caveat that the operational reading is oversold.

**2. From the wild part.** The answer is no. `Result` is just the hypothesis restated.
- By `residual_eq`, the residual along n is r(n) = D·⟨v_Mat − v_CMB, n⟩/c, with D > 0. That follows from the World's built-in modelling equations (`cmb_kinematic`, `counts_ellisBaldwin`). The observer velocity δ cancels by construction, because both boosted quantities are defined with the same linear factor D.
- The rest is basic linear algebra: an orthonormal triad in ℝ³ is a basis, so a vector orthogonal to all three is zero.
- The proof's own `reverse` lemma shows `Result` ⇔ v_Mat ≠ v_CMB. So `Result` is the hypothesis rewritten as "a nonzero vector has a nonzero component in any orthonormal basis."

No physics content about anisotropy is used beyond the bare statement v_Mat ≠ v_CMB, so the hypothesis does only trivial, decorative work. The "every observer" part is also no discovery. The Ellis–Baldwin test compares the count dipole to the expected kinematic dipole, so any common observer boost drops out of that comparison. The model just builds this in.

**3. Novelty.** The Ellis–Baldwin test (1984) is a known method, and so is the Secrest et al. quasar dipole anomaly, which is the mismatch between the matter and CMB rest frames. One search found no paper stating this exact "orthogonal triad" form. But that form adds nothing beyond linear algebra, so it is not a new result. Search used: "Ellis-Baldwin test quasar dipole CMB dipole consistency independent of observer velocity Secrest".

**Verdict:** not worth keeping. `Result` is a tautological restatement of the hypothesis, and only the first-order kinematic model and ℝ³ linear algebra stand behind it.

Sources:
- [Secrest et al. 2020, A Test of the Cosmological Principle with Quasars (arXiv:2009.14826)](https://arxiv.org/pdf/2009.14826)
- [Secrest 2025 review of the Ellis–Baldwin test (arXiv:2501.06450)](https://arxiv.org/pdf/2501.06450v1)
- [The CatWISE2020 Quasar dipole: A Reassessment of the Cosmic Dipole Anomaly (arXiv:2511.00822)](https://arxiv.org/pdf/2511.00822)
- [Testing the cosmological principle with quasars (arXiv:2606.00551)](https://arxiv.org/pdf/2606.00551)
- [arXiv:2602.05700](https://arxiv.org/html/2602.05700v2)
