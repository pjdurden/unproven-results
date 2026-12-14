# A mid-frame observer sees the quasar count dipole pointing exactly opposite the CMB dipole

- Hypothesis: #59 The cosmological principle is false ([file](../../hypotheses/059-the-cosmological-principle-is-false.md), [Lean](../../formal/H059.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [059-a-mid-frame-observer-sees-the-quasar-count-dipole-pointing-e-try3.lean](059-a-mid-frame-observer-sees-the-quasar-count-dipole-pointing-e-try3.lean)

## Result
In any world of the model, there is an observer for which two things hold. Its velocity relative to us, to the CMB frame and to the matter frame is below c in each case. And there is a sky direction n that is both:
- the observer's strictly hottest CMB direction, and
- the observer's strictly lowest source-count direction.

So this observer sees the CMB dipole and the source-count dipole exactly antiparallel. Neither dipole is zero.

If matter and the CMB share a rest frame, this cannot happen for any observer at any velocity. Both maps then have dipoles along the same vector, with positive factors 1 and 2 + x(1+α). Every observer sees them aligned, or sees both vanish together. So a whole-sky anti-alignment seen by some physical observer requires the Secrest–Sarkar frame mismatch, and the mismatch is enough to produce it. The proof gives the observer explicitly: it moves at the midpoint of the two rest-frame velocities.

## How it follows from the hypothesis
1. From `vMat ≠ vCMB`, set a = ½(vMat − vCMB). Then a ≠ 0.
2. Sphere lemma: n = −a/‖a‖ is a unit vector. ⟨a, n⟩ = −‖a‖. For every unit m, Cauchy–Schwarz gives ⟨a, m⟩ ≥ −‖a‖. The point m = a/‖a‖ gives ⟨a, m⟩ = ‖a‖ > −‖a‖. So ⟨a, ·⟩ reaches a strict minimum at n on the sphere.
3. Take the observer with velocity u = −½(vCMB + vMat) relative to us. To first order its velocity relative to the CMB is vCMB + u = −a, and relative to matter it is vMat + u = a. By the triangle inequality, ‖u‖, ‖−a‖ and ‖a‖ are each at most ½(‖vCMB‖ + ‖vMat‖) < c.
4. This observer's CMB map is T0(1 − ⟨a, m⟩/c). Because T0, c > 0, the strict minimum in step 2 makes n the strict maximum of the CMB temperature.
5. Its count map is n̄(1 + (2 + x(1+α))⟨a, m⟩/c). Because n̄, c > 0 and 2 + x(1+α) > 0, the same minimum makes n the strict minimum of the counts.
6. `reverse`: if some observer has a strict CMB maximum at n and a count minimum at n, then vMat ≠ vCMB. If the two velocities were equal, both maps would be increasing functions of one number p(m) = ⟨vCMB + u, m⟩/c. The strict CMB maximum gives p(m) < p(n) for some m. Multiplying by the positive constants then puts the counts at m strictly below the counts at n, which contradicts n being the count minimum. `needs` follows by applying `reverse` to the world from `notAlways`.

## Why the hypothesis is needed
When vMat = vCMB, every observer's two maps are increasing affine functions of the same number ⟨vCMB + u, m⟩. The CMB hot pole is then always the count-excess pole, never the count-deficit pole. The world `mkWorld 0 0` from `notAlways` is such a case, so Result fails there (`needs`). `reverse` shows that Result implies the hypothesis.

```lean
/-- The Ellis–Baldwin amplification factor `2 + x(1+α)`. -/
def ebFactor (w : World) : ℝ := 2 + w.x * (1 + w.alpha)

/-- CMB temperature map seen by an observer moving with velocity `u` relative to us
(first order in v/c). -/
def boostTemp (w : World) (u : EuclideanSpace ℝ (Fin 3)) (n : S2) : ℝ :=
  w.T0 * (1 + @inner ℝ _ _ (w.vCMB + u) (n : EuclideanSpace ℝ (Fin 3)) / w.c)

/-- Source-count map seen by an observer moving with velocity `u` relative to us. -/
def boostCounts (w : World) (u : EuclideanSpace ℝ (Fin 3)) (n : S2) : ℝ :=
  w.nbar * (1 + ebFactor w * @inner ℝ _ _ (w.vMat + u) (n : EuclideanSpace ℝ (Fin 3)) / w.c)

/-- Some subluminal observer finds one direction that is at once its strictly hottest CMB
direction and its strictly emptiest source-count direction: the two dipoles are antiparallel. -/
def Result (w : World) : Prop :=
  ∃ u : EuclideanSpace ℝ (Fin 3), ‖u‖ < w.c ∧ ‖w.vCMB + u‖ < w.c ∧ ‖w.vMat + u‖ < w.c ∧
    ∃ n : S2, (∀ m : S2, boostTemp w u m ≤ boostTemp w u n) ∧
      (∀ m : S2, boostCounts w u n ≤ boostCounts w u m) ∧
      (∃ m : S2, boostTemp w u m < boostTemp w u n) ∧
      (∃ m : S2, boostCounts w u n < boostCounts w u m)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English opens with "In any world of the model, there is an observer…". That is not true. `notAlways` builds the world `mkWorld 0 0`, and the English's own `needs` argument shows Result fails there. Result only holds in worlds where `vMat ≠ vCMB`, so the headline overclaims. It also calls u the "midpoint" observer, but u = −½(vCMB + vMat) is the negated midpoint. The proof uses it correctly, but the name is misleading. There is a smaller physics problem too. Composing velocities by simple addition ("vCMB + u") is only valid to first order. The Lean definitions of `boostTemp` and `boostCounts` build this in as a definition and never derive it.
- **FROM_WILD:** Result is just the hypothesis restated. Within the model, `reverse` together with the forward direction shows that Result ⇔ `vMat ≠ vCMB`. The content is elementary linear algebra: two dipole maps ⟨vCMB+u, m⟩ and ⟨vMat+u, m⟩ with positive coefficients. Shifting by u lets you choose any common offset. If the two vectors differ, you can make their sum zero and get antiparallel dipoles. If they are equal, you can't. The only physics used is the dipole forms assumed in the `World` structure (the kinematic CMB dipole and Ellis–Baldwin). Nothing depends on the contested empirical claim beyond "two vectors are unequal". Saying "some boosted observer sees antiparallel dipoles" is just a frame-dependent way of saying "the dipole vectors differ", and it isn't a new observable. We on Earth see the two dipoles roughly aligned, about 27° apart, with different amplitudes. That observation is the actual content, and Result says nothing about it.
- **NOVELTY:** The underlying fact is known: the Ellis–Baldwin dipole amplitude is [2 + x(1+α)]v, and finding that the matter and CMB dipole vectors differ is exactly the Secrest et al. result. The antiparallel-observer framing turned up nothing in my search. It is a trivial consequence of vector subtraction, not a new result.
- **Verdict:** Not worth keeping. It restates the hypothesis as a tautology, and the English summary overclaims.
- **Search:** "quasar number count dipole CMB dipole rest frame mismatch Ellis-Baldwin observer velocity antiparallel"
- **Sources:** [arXiv:2111.03616](https://arxiv.org/pdf/2111.03616), [arXiv:2212.04925](https://arxiv.org/pdf/2212.04925v1), [arXiv:2511.00822](https://arxiv.org/pdf/2511.00822), [ORA Oxford (MNRAS 2026)](https://ora.ox.ac.uk/objects/uuid:28ed9d59-98eb-4bcd-82ac-ebac079567cf/files/rvh53wz25g), [arXiv:2009.14826](https://arxiv.org/abs/2009.14826)
