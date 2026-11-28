# A subluminal observer sees the radio-source sky as the exact negative of a non-isotropic CMB sky

- Hypothesis: #59 The cosmological principle is false ([file](../../hypotheses/059-the-cosmological-principle-is-false.md), [Lean](../../formal/H059.lean))
- Date: 2026-11-28
- Status: REJECTED
- Lean: [059-a-subluminal-observer-sees-the-radio-source-sky-as-the-exact-try3.lean](059-a-subluminal-observer-sees-the-radio-source-sky-as-the-exact-try3.lean)

## Result
Suppose matter and the CMB have different rest frames. Then some observer moving slower than light sees the two skies as mirror images. In every direction n, that observer's fractional excess in source counts is exactly minus their fractional CMB temperature excess. So their CMB hot pole is exactly the deficit pole of the counts. The CMB this observer sees is not isotropic, so this is not the trivial case where both skies are flat.

In standard cosmology this cannot happen. If the two frames coincide, every observer's count dipole is their CMB dipole times the Ellis–Baldwin factor K = 2 + x(1+α), which is positive. The two maps then lean the same way everywhere. They can only be exact negatives of each other if both are isotropic.

The observer's velocity is v = (v_CMB + K v_Mat)/(1+K). This is a weighted average of the two frame velocities, with the matter frame weighted by the source-population factor K.

## How it follows from the hypothesis
1. K = 2 + x(1+α) > 0, because x > 0 and α > 0. Write s = 1/(1+K), so s(1+K) = 1.
2. Define v = s (v_CMB + K v_Mat). By the triangle inequality, ‖v‖ ≤ s(‖v_CMB‖ + K‖v_Mat‖) < s(c + Kc) = c. So the observer is slower than light.
3. Take any direction n, and let a = ⟨v_CMB, n⟩ and b = ⟨v_Mat, n⟩. By linearity:
   - the count contrast is K(b − s(a+Kb))/c;
   - the temperature contrast is (a − s(a+Kb))/c.

   Their sum is (a+Kb)(1 − s(1+K))/c = 0. So in every direction the count contrast is minus the temperature contrast.
4. By the hypothesis, d = v_CMB − v_Mat ≠ 0. Take n = d/‖d‖, which is a point on the celestial sphere. Then a − b = ‖d‖ > 0.
5. In that direction the temperature excess is a − s(a+Kb) = sK(a − b) = sK‖d‖ > 0. So the observed temperature differs from T0 by T0 · sK‖d‖/c > 0, and the observer's CMB is not isotropic.

## Why the hypothesis is needed
Suppose v_Mat = v_CMB, and take any observer v. Write a = ⟨v_CMB − v, n⟩. The mirror relation then says Ka/c = −a/c, so (K+1)a/c = 0. Since K+1 > 0, a = 0 in every direction. That makes the observer's CMB isotropic, so no observer has the property in the Result (lemma `shared_fails`). The isotropic world `mkWorld 0 0` is an explicit case of this, and it gives `needs`.

```lean
/-- The Ellis–Baldwin amplification factor `2 + x(1+α)`. -/
def ebK (w : World) : ℝ := 2 + w.x * (1 + w.alpha)

/-- CMB temperature seen by an observer moving with velocity `v` relative to us
(first-order velocity addition). -/
def observerTemp (w : World) (v : EuclideanSpace ℝ (Fin 3)) (n : S2) : ℝ :=
  w.T0 * (1 + @inner ℝ _ _ (w.vCMB - v) (n : EuclideanSpace ℝ (Fin 3)) / w.c)

/-- Source counts seen by an observer moving with velocity `v` relative to us
(first-order Ellis–Baldwin effect). -/
def observerCounts (w : World) (v : EuclideanSpace ℝ (Fin 3)) (n : S2) : ℝ :=
  w.nbar * (1 + ebK w * @inner ℝ _ _ (w.vMat - v) (n : EuclideanSpace ℝ (Fin 3)) / w.c)

/-- Mirror observer: some subluminal observer sees the fractional count contrast equal to
minus the fractional CMB temperature contrast in every direction, while the CMB they see
is not isotropic. -/
def Result (w : World) : Prop :=
  ∃ v : EuclideanSpace ℝ (Fin 3), ‖v‖ < w.c ∧
    (∀ n : S2, observerCounts w v n / w.nbar - 1 = -(observerTemp w v n / w.T0 - 1)) ∧
    ∃ n : S2, observerTemp w v n ≠ w.T0
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **MATCH.** The central English claim matches `Result`: some subluminal observer `v` sees fractional count contrast = −(fractional CMB contrast) in every direction, and their CMB is not isotropic. Some of the English goes beyond `Result`, but it is framed as background or as part of the proof, not as the claim itself. That includes the "standard cosmology can't do this" converse (`shared_fails`) and the explicit formula v = (v_CMB + K v_Mat)/(1+K). So I accept it.
- **FROM_WILD: NO.** Inside this model, the result is a rewording of `vMat ≠ vCMB` dressed up as a physical observer.
  - Both skies are first-order dipoles, linear in the observer's velocity. The contrasts are K⟨vMat − v, n⟩/c and ⟨vCMB − v, n⟩/c.
  - Making one exactly minus the other is a single linear equation for v, solved by the weighted average. The triangle inequality keeps that v below c.
  - The non-isotropy condition holds exactly when vCMB ≠ vMat.
  - So, within the model, `Result ⇔ Hypothesis`. That is two-dipole linear algebra plus the modelling assumptions (K > 0, first-order Ellis–Baldwin and Doppler). The "wild" content serves only as the nonzero vector d.
  - The model also strips out everything that makes the hypothesis wild. Nothing about anisotropy on the largest scales, dark energy, or the observed excess amplitude enters. The cosmological principle is reduced to two velocity vectors being unequal.
  - Physically, the "mirror observer" has no use as an observable or a test. It is a frame invented after the fact, it says nothing about Secrest et al.'s actual measurement (a dipole amplitude about 2× expectation, roughly aligned with the CMB dipole), and it does not separate the kinematic explanation from the intrinsic one.
- **NOVELTY.** One search turned up no paper that names such a "mirror frame". The underlying content, though, is standard. It is the Ellis–Baldwin kinematic dipole (amplitude [2 + x(1+α)]β, aligned with the CMB dipole) together with the known amplitude mismatch. That nobody has published the mirror frame reflects that it is trivial, not that it is a discovery.
- **Verdict: not worth keeping.** It is a tautology in physics clothing.

Sources:
- [arXiv 2602.05700](https://arxiv.org/html/2602.05700v3)
- [On the kinematic cosmic dipole tension (2111.03616)](https://arxiv.org/pdf/2111.03616)
- [Testing the CP with CatWISE quasars (2212.07733)](https://arxiv.org/pdf/2212.07733)
- [CatWISE2020 quasar dipole reassessment (2511.00822)](https://arxiv.org/pdf/2511.00822)
- [arXiv 2404.07929](https://arxiv.org/pdf/2404.07929v2)
