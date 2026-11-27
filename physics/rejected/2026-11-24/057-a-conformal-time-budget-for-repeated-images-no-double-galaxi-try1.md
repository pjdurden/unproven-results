# A conformal-time budget for repeated images: no double galaxies today, and no view of our own galaxy ever

- Hypothesis: #57 Space is finite and wraps around ([file](../../hypotheses/057-space-is-finite-and-wraps-around.md))
- Date: 2026-11-24
- Status: REJECTED by the AI check
- Novelty: see check

## Hypothesis assumed

Precise formulation used: physical space is M = X/Γ. Here X is the simply connected flat space E³, and Γ is a nontrivial discrete group of isometries acting freely. The metric is ds² = a(η)²(−dη² + dx²), in units c = 1. Conformal time and comoving distance are both quoted as comoving lengths. Γ may contain screw motions or glide reflections, so this is not restricted to the 3-torus.

Let x₀ be our comoving position and define

ℓ = min over g ≠ 1 of |g x₀ − x₀|,

the length of the shortest closed loop through us. "Not much larger than the horizon" means that ℓ is finite and of order the diameter of the last-scattering sphere.

## Result

Notation: η₀ is conformal time today. η_obs is the conformal time of observation, possibly in the future. η_∞ is the finite limit of conformal time in the far future of ΛCDM.

**(A) Budget inequality.** If one comoving object is seen at η_obs in two distinct topological images, showing it at conformal times η₁ and η₂, then

**η₁ + η₂ ≤ 2η_obs − ℓ.**

This holds for every Γ, with or without rotations, and for every source position. It involves only the loop length at our position. For a given loop of length ℓ it is sharp: equality holds when the source lies on the segment joining x₀ to its nearest clone.

**(B) Today.** Insert the matched-circle bound, taken as ℓ ≥ 0.97 × 2χ\* ≈ 26.9 Gpc. For any comoving object seen twice today:
- with photons from after recombination, every image has z ≳ 136, and at least one has z ≳ 290;
- with any messenger travelling at light speed, every image has z ≳ 92.

Hence no galaxy or quasar at z < 90 can have a visible topological duplicate today. Galaxy-catalog searches for ghost images cannot improve on the circle bound.

**(C) Future.** In ΛCDM with constant Λ:
1. We can never see our own galaxy around a closed loop, because this needs ℓ < η_∞ ≈ 19.3 Gpc. The loop is at least 1.4 times too long.
2. No galaxy that formed at z ≤ 15 can be seen twice until at least about 15 Gyr from now. If ℓ > 31.1 Gpc, this never happens.
3. If ℓ > 2η_∞ ≈ 38.5 Gpc, no comoving object or event location is ever seen twice by any messenger.

## Why it matters

The popular picture of this hypothesis is seeing the back of your own galaxy. Combining existing data with the measured acceleration rules that picture out for all time, while the hypothesis itself survives. The result also sorts topologies into three permanent classes:
- 26.9 < ℓ < 31.1 Gpc: ghost galaxies are possible in the future.
- 31.1 < ℓ < 38.5 Gpc: only pregalactic matter can ever be duplicated.
- ℓ > 38.5 Gpc: nothing is ever duplicated.

It is falsifiable. One confirmed pair of topological images of a z < 90 object would contradict either the circle bound or the framework. Correlation signatures without repeated images are not limited by this argument.

## Logic

1. **Images.** Lift the object to X. Its copies are the points of the orbit Γp. Two distinct images correspond to points p and gp with g ≠ 1. Their comoving distances from us are d₁ = |p − x₀| and d₂ = |gp − x₀|.

2. **Move the isometry onto the observer.** Since g is an isometry, d₂ = |p − g⁻¹x₀|.

3. **Triangle inequality.**

   d₁ + d₂ = |x₀ − p| + |p − g⁻¹x₀| ≥ |x₀ − g⁻¹x₀| ≥ ℓ.

   The rotation part of g has dropped out. This matters because with screw motions the separation |gp − p| can be much shorter than ℓ for sources near the screw axis. The sum d₁ + d₂ still cannot be shorter than ℓ.

4. **Light cone.** A null ray gives d_i = η_obs − η_i. Substituting in step 3 gives (A). Every term is a comoving length, so the dimensions agree.

5. **Background numbers.** Take Ω_m = 0.315, Ω_Λ = 0.685, h = 0.674, 1/H₀ = 4.448 Gpc.
   - η₀ ≈ 14.16 Gpc, recombination η\* ≈ 0.28 Gpc, χ\* = η₀ − η\* ≈ 13.88 Gpc.
   - Remaining conformal time, with u = 1/a: η_∞ − η₀ = H₀⁻¹ ∫₀¹ du (Ω_m u³ + Ω_Λ)^(−1/2) ≈ 1.150/H₀ ≈ 5.11 Gpc.
   - So η_∞ ≈ 19.27 Gpc and 2η_∞ ≈ 38.5 Gpc.
   - At high redshift, η(a) ≈ 15.85 Gpc × [√(a + a_eq) − √a_eq], with a_eq ≈ 1/3400. This gives η(z = 1090) ≈ 0.28 Gpc, as it should.

6. **Today.** With ℓ ≥ 26.93 Gpc, (A) gives η₁ + η₂ ≤ 28.32 − 26.93 = 1.39 Gpc.
   - Photons have both η_i ≥ 0.28, so the later one is at most 1.11 Gpc. Then √(a + a_eq) ≤ 0.0872 and z ≳ 136.
   - The smaller of the two is at most 0.695 Gpc, so that image has z ≳ 290.
   - For any messenger, η_i ≥ 0, so each is at most 1.39 Gpc and z ≳ 92.

   This proves (B), given the inputs.

7. **Self-image.** Put p = x₀. The nontrivial image is at distance at least ℓ, so seeing it requires ℓ ≤ η_obs − η_emit < η_∞. But ℓ ≥ 26.9 Gpc > 19.3 Gpc, so (C1) follows. The conclusion would survive weakening the circle bound from 0.97 to 0.70, since η_∞/(2χ\*) ≈ 0.694.

8. **Ghost galaxies.** Formation at z ≤ 15 means η_i ≥ η(z = 15) ≈ 3.70 Gpc for both images.
   - (A) requires η_obs ≥ ℓ/2 + 3.70 ≥ 17.17 Gpc.
   - The remaining conformal time is then at most 2.10 Gpc, which gives a ≳ 2.55.
   - Using t = (2/(3H₀√Ω_Λ)) asinh(√(Ω_Λ/Ω_m) a^(3/2)), the wait is about 1.06/H₀ ≈ 15 Gyr.
   - Since η_obs < η_∞, it never happens if ℓ > 2(19.27 − 3.70) ≈ 31.1 Gpc.

9. **Nothing repeated.** With η_i ≥ 0 and η_obs < η_∞, (A) is impossible if ℓ > 2η_∞. This proves (C3).

10. **Checks.**
    - ℓ → ∞: the right side of (A) is negative, so there are no duplicates, as in simply connected space.
    - Both images on the last-scattering surface, η₁ = η₂ = η\*: (A) becomes ℓ ≤ 2χ\*, the standard condition for intersecting last-scattering spheres. The circle radius is arccos(ℓ/2χ\*), so ℓ = 0.97 × 2χ\* corresponds to about 14 degrees, consistent with searches being limited at small circle radius.
    - Cubic torus of side L, source at the midpoint L/2 along an axis: d₁ = d₂ = L/2, so (A) is saturated.
    - Λ → 0: η_∞ diverges, so (C) disappears. The future prohibitions come from acceleration and the loop bound together.

## Where the hypothesis is used

Steps 1 to 3 need a nontrivial Γ. Without it there is no second image and no ℓ. Finiteness of ℓ makes the three classes in (C) nonempty statements about possible worlds. The isometry property of Γ, meaning that space locally looks the same on going around, is what moves g from the source to the observer in step 2. For fully compact M every point has nontrivial loops, but the argument needs only one compact direction.

## Extra inputs

- Flat FLRW background with null geodesics straight in comoving coordinates: assumed, standard.
- Triangle inequality in E³: standard theorem. It also holds in H³ and S³, so (A) extends to them if the relevant geodesics obey d = η_obs − η. The numbers here are for flat space.
- ΛCDM parameters as in step 5, with constant Λ forever: assumed. Needed for (C), not (A).
- Matched-circle null result read as ℓ ≥ 0.97 × 2χ\* at our position: assumed empirical input. Published circle searches quote limits near this level, with the exact fraction depending on the minimum circle radius and search type. I treat it as a parameter.
- Objects comoving: approximation. A peculiar speed of 10⁻³ to 2 × 10⁻³ shifts comoving positions by at most about 0.04 Gpc over the whole history. This is negligible beside the 7.7 Gpc margin in (C1). Added to ℓ in (B), it changes the redshift limits by only a few percent.
- Weak lensing neglected: assumed. Its effect on arrival times is far below the margins here.
- No galaxies before z = 15: assumed, used only in (C2). An earlier epoch moves 15 Gyr and 31.1 Gpc smoothly according to step 8.

## Weakest step

The weakest step is the empirical input ℓ ≥ 0.97 × 2χ\*, not the geometry. (A) is elementary and independent of it. (B) is sensitive to it, because the budget 2η₀ − ℓ is a small difference of large numbers: lowering 0.97 to 0.90 raises it from 1.39 to about 3.3 Gpc and weakens the any-messenger limit to roughly z ≳ 18. (C1) is robust, as step 7 shows. (C2) and (C3) also extrapolate constant Λ to the infinite future. If dark energy decays, η_∞ can grow and the "never" statements can fail.

## Check report (separate AI call)
VERDICT: INVALID
NOVELTY: NOT FOUND
NOTES:

**Summary.** The geometric core (A) and the photon and galaxy numbers hold up. The result fails as stated because the "any messenger" claims rest on η_i ≥ 0, which is neither derived, part of the hypothesis, nor listed under Extra inputs. Two smaller defects follow.

**Decisive gap: η_i ≥ 0 (steps 6 and 9; last bullet of B; C3; the third "permanent class")**
- Step 5 sets η = 0 by extrapolating the radiation and matter solution back to a → 0. Steps 6 and 9 then use η_i ≥ 0 for "any messenger".
- (A) bounds only the sum η₁ + η₂, from above. A bound on each image therefore needs a lower bound on the other. That lower bound assumes light cones end at the hot-big-bang surface η = 0.
- With an inflationary (or bouncing) pre-phase, conformal time continues to η < 0. For N e-folds it extends to about −1/(a_i H_inf), which can be far below −η₀.
- Counterexample: take a comoving worldline p with d₁ = |p − x₀| = 5 Gpc and d₂ = |gp − x₀| = 22 Gpc.
  - Since d₁ + d₂ = 27 Gpc, take ℓ = 27 Gpc, with p on the segment. This is allowed by the circle bound.
  - Seen today, η₁ ≈ 9.2 Gpc (z ≈ 2) and η₂ ≈ −7.8 Gpc.
  - A null gravitational wave emitted on that worldline during inflation and reaching us now is the second image. (A) is satisfied: 1.4 ≤ 28.32 − 27 = 1.3 to rounding, with equality.
  - The z ≳ 92 bound fails for the first image.
- Likewise (C3), "no comoving object or event location is ever seen twice by any messenger", and "ℓ > 38.5 Gpc: nothing is ever duplicated" do not follow for primordial gravitons. The wording "comoving object or event location… any messenger" explicitly covers this case.
- The FLRW bullet assumes a flat background with straight null geodesics. It does not assume that the hot big bang is the start of the light cone. Inflation is neither excluded by the hypothesis nor mentioned.
- Repair: add "messengers emitted after the end of inflation (η ≥ 0)". For photons use η_i ≥ η\*, which makes the (C3) threshold 2(η_∞ − η\*) ≈ 38.0 Gpc.
- The photon-only part of (B), the no-duplicate-galaxy statement, (C1) and (C2) survive.

**Secondary defects**
- Peculiar velocity: the submission allows a 0.04 Gpc shift and says the limits move "only a few percent".
  - Adding 0.04 to the 1.39 Gpc budget gives √(a + a_eq) = 0.0902 + 0.0171, so z ≳ 88. By its own allowance, the "any messenger" limit falls below the z < 90 headline.
  - The 0.04 is an overestimate, because the source moves only between η₁ and η₂. The submission does not make that argument. The galaxy claim, using photons, is unaffected.
- Rounding: η = 1.11 Gpc gives z ≈ 136, but 1.39 Gpc at full precision (1.393 Gpc) gives z ≈ 135. "z ≳ 136" is rounded the wrong way for a lower bound.
- The S³ extension needs a further restriction. Beyond the antipode, d = η_obs − η no longer equals the geodesic distance, and repeated images need not come from g ≠ 1. The submission's caveat only gestures at this.

**Step-by-step check (derivation, not proof)**
- Steps 1–3: correct. With p and gp in X, |gp − x₀| = |p − g⁻¹x₀|, so d₁ + d₂ ≥ |x₀ − g⁻¹x₀| ≥ ℓ, for rotations and glides too. Sharpness on the segment is correct. It is elementary, but not a restatement of the hypothesis.
- Step 4: correct. All terms are comoving lengths.
- Step 5: recomputed.
  - ∫₀¹ du (0.315u³ + 0.685)^(−1/2) = 1.2083 × 0.9516 = 1.150, which gives 5.11 Gpc and η_∞ = 19.27 Gpc.
  - The prefactor is 2 × 4.448/√0.315 = 15.85, and η(1090) = 0.280 Gpc.
- Step 6: arithmetic correct apart from rounding (z ≈ 136, 291, 92). The last requires η_i ≥ 0, which is the gap above.
- Step 7: correct. 26.93 > 19.27, and 19.27/27.76 = 0.694. The ratio is 1.397, so "at least 1.4" is also rounded up.
- Step 8: correct given formation at z ≤ 15. η(15) = 3.70 Gpc. Remaining 2.10 Gpc gives u ≈ 0.393, a ≈ 2.55, Δt = (2.006 − 0.951)/H₀ ≈ 1.055/H₀ ≈ 15.3 Gyr. The threshold is 31.1 Gpc.
- Step 9: not established, because of the gap above.
- Step 10: limits pass. ℓ → ∞, the LSS limit ℓ ≤ 2χ\*, arccos 0.97 = 14.07°, torus midpoint and Λ → 0 are all correct. No check tests η → 0 or earlier.
- Sensitivity: 0.90 gives 3.34 Gpc and z ≈ 18. Correct.
- Hypothesis use: Γ nontrivial and ℓ finite are used and not strengthened. Anomalies and isotropy breaking are not used.
- Existing bounds: 0.97 is weaker than the published 98.5% of the LSS diameter (about 26 Gpc as quoted there), so it is conservative. That search covered circle radii 10°–90° and centre separations 11°–180°. COMPACT confirms the bound applies to loops through us, which is how the submission uses it.

**Search**

I searched for future visibility of cosmic topology, self-images of our galaxy with Λ, ghost-image redshift limits versus the circle bound, and future circles and horizons. I read the abstract of 2210.11426 and queried the text of its v4, queried the abstract of 1206.2939 and the text of the 2606.24886 review, and used search summaries for the rest. I found no paper with η₁ + η₂ ≤ 2η_obs − ℓ, the z ≳ 92/136/290 limits, or the 31.1/38.5 Gpc classes. This was not an exhaustive search. The ingredients are known: the criterion that multiple images require χ_obs to exceed the injectivity radius, and the point that CMB circles reach further than catalogues.

Closest prior work:
- https://arxiv.org/abs/2210.11426 – loop through us, missing circles, clones; nothing found on future horizon or conformal time
- https://arxiv.org/abs/2211.02603 – 98.5% bound through our location; loops elsewhere can be 2–6 times shorter
- https://arxiv.org/abs/1206.2939 – source of the circle bound
- https://arxiv.org/abs/2606.24886 – 2026 review; defines clones; no triangle-inequality budget found
- https://arxiv.org/abs/gr-qc/0202094 – detectability in flat universes by multiple images
- https://arxiv.org/abs/1103.1466 – cosmic crystallography; CMB methods constrain more because they cover a larger region
- https://arxiv.org/abs/0802.2236 – Luminet: no circles or ghost galaxy images in larger spaces, but correlations may remain
- https://arxiv.org/abs/gr-qc/9804006 – Past and Future of Cosmic Topology
