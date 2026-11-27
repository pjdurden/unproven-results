# A conformal-time budget for repeated images: no double galaxies today, and no view of our own galaxy ever

- Hypothesis: #57 Space is finite and wraps around ([file](../../hypotheses/057-space-is-finite-and-wraps-around.md))
- Date: 2026-11-24
- Status: NOT LEAN-PROVEN (prose only, AI-checked before Lean was required); not reviewed by a human
- Novelty: no prior work found in one AI web search, which does not prove it is new

## Hypothesis assumed

Precise formulation: physical space is M = E³/Γ, where Γ is a nontrivial discrete group of isometries of flat space acting freely. The metric is ds² = a(η)²(−dη² + dx²) with c = 1. Conformal time and comoving distance are both quoted as comoving lengths. Γ may contain screw motions or glide reflections, so M need not be a 3-torus.

Let x₀ be our comoving position today, and define

ℓ = min over g ≠ 1 of |g x₀ − x₀|,

the length of the shortest closed loop through us. "Not much larger than the horizon" means that ℓ is finite and of the order of the diameter 2χ\* of the last-scattering sphere.

## Result

Notation: η₀ is conformal time today, η\* is recombination, χ\* = η₀ − η\*, and η_∞ is the finite far-future limit in ΛCDM. The zero of η is the a → 0 limit of the radiation plus matter solution. It is only a label: no claim below assumes that light cones end there. "Seen" means seen in light emitted after recombination. Primordial gravitational waves and neutrinos are not covered by (B) or (C).

**(A) Budget inequality.** Suppose a comoving object is seen at conformal time η_obs, from comoving position x₀, in two distinct topological images showing it at η₁ and η₂. Then

**η₁ + η₂ ≤ 2η_obs − ℓ.**

It holds for every Γ and every source position, and involves only the loop length at our position. It is sharp: equality holds for a source on the segment joining x₀ to its nearest clone. If the source moves with coordinate speed at most β < 1, the right side gains β|η₁ − η₂|.

**(B) Today.** Write ℓ ≥ 2fχ\* for the matched-circle bound, and δᵢ = ηᵢ − η\* ≥ 0. Then

**δ₁ + δ₂ ≤ 2(1 − f)χ\* + β|δ₁ − δ₂|.**

For f = 0.97 and any source with β ≤ 0.01:
- both images have z > 130, and at least one has z > 280;
- hence no galaxy or quasar at z < 130 has a visible topological duplicate today.

Two images of one object, both at z ≤ 15, are excluded under the weaker condition f > 0.76.

**(C) Future**, for ΛCDM with constant Λ and f = 0.97 (ℓ ≥ 26.9 Gpc):
1. We can never see our own galaxy around a closed loop. This would need ℓ below about 19.3 Gpc.
2. No object can show two images that are both at emission redshift z ≤ 15 (as measured today, 1 + z = 1/a_emit) until about 15 Gyr from now. If ℓ > 31.3 Gpc, this never happens.
3. If ℓ > 38.1 Gpc, nothing is ever seen twice in light emitted after recombination.

## Why it matters

The popular picture of this hypothesis is seeing the back of your own galaxy. Existing data plus acceleration rule that out for all time, while the hypothesis survives. Allowed topologies fall into three classes:
- 26.9 < ℓ < 31.1 Gpc: duplicated galaxies are possible in the far future, for suitably placed sources.
- 31.3 < ℓ < 38.0 Gpc: at least one of any two images must show matter from before z = 15.
- ℓ > 38.1 Gpc: there are no repeated images in light, ever.

The small gaps between classes are margins for our own motion and rounding. The result is falsifiable: one confirmed topological pair with a member at z < 130 contradicts the circle bound or the framework. Correlation signatures that need no repeated image are not limited by this argument.

## Logic

1. **Images.** Lift the source worldline to E³ as p(η). Two distinct images are copies related by some g ≠ 1, at p(η₁) and g p(η₂), with distances d₁ = |p(η₁) − x₀| and d₂ = |g p(η₂) − x₀|.

2. **Move the isometry onto the observer.** Since g is an isometry, d₂ = |p(η₂) − g⁻¹x₀|.

3. **Triangle inequality.**

   d₁ + d₂ ≥ |x₀ − g⁻¹x₀| − |p(η₁) − p(η₂)| ≥ ℓ − β|η₁ − η₂|.

   The rotation part of g drops out. With screw motions, |gp − p| can be shorter than ℓ for sources near the axis, but d₁ + d₂ cannot be shorter than ℓ for a comoving source (β = 0).

4. **Light cone.** Null rays give dᵢ = η_obs − ηᵢ. Substitution gives (A). All terms are comoving lengths. The sign of ηᵢ is not used. (A) caps only the sum, so any bound on a single image needs a lower bound on the other. That bound is ηᵢ ≥ η\* for the light considered here.

5. **General threshold.** Suppose both ηᵢ ≥ η_m. Then η₁ + η₂ ≥ 2η_m + |η₁ − η₂|, so (A) with motion implies

   2η_obs − ℓ ≥ 2η_m + (1 − β)|η₁ − η₂| ≥ 2η_m.

   A repeated image therefore requires **η_obs ≥ η_m + ℓ/2**, for any subluminal source. Source motion drops out of this condition.

6. **Background numbers.** Take Ω_m = 0.315, Ω_Λ = 0.685, 1/H₀ = 4.448 Gpc.
   - At high redshift, η(a) ≈ 15.85 Gpc × [√(a + a_eq) − √a_eq] with a_eq = 1/3400. This gives η\* ≈ 0.28 Gpc and η(z = 15) ≈ 3.70 Gpc.
   - η₀ ≈ 14.16 Gpc and χ\* ≈ 13.88 Gpc.
   - With u = 1/a, η_∞ − η₀ = H₀⁻¹ ∫₀¹ du (Ω_m u³ + Ω_Λ)^(−1/2) ≈ 1.150/H₀ ≈ 5.11 Gpc, so η_∞ ≈ 19.27 Gpc.

7. **Today, result (B).** Put η_obs = η₀ and ℓ ≥ 2fχ\* in (A). Since 2η₀ − 2fχ\* = 2η\* + 2(1 − f)χ\*, subtracting 2η\* gives the stated inequality. For f = 0.97 the budget is 0.833 Gpc. Since δᵢ ≥ 0:
   - |δ₁ − δ₂| ≤ max δ ≤ δ₁ + δ₂, so max δ ≤ 0.833/(1 − β) ≤ 0.841 Gpc. Then η ≤ 1.121 Gpc, √(a + a_eq) ≤ 0.0879, and z ≥ 133. I quote z > 130.
   - The sum is at most 0.841, so min δ ≤ 0.421 Gpc. Then η ≤ 0.701 Gpc and z ≥ 287. I quote z > 280.
   - For two images at z ≤ 15, step 5 with η_m = 3.70 needs ℓ ≤ 2(14.16 − 3.70) = 20.92 Gpc, or f ≤ 0.754.

8. **Our own motion.** At a later time we sit at x₀′ with |x₀′ − x₀| ≤ s. Since g is an isometry, ℓ at x₀′ is at least ℓ − 2s. With peculiar speed below 2 × 10⁻³ and remaining conformal time 5.11 Gpc, 2s ≤ 0.021 Gpc.

9. **Self-image, (C1).** Light from our lifted galaxy worldline at g p(η_e) must travel d = η_obs − η_e < η_∞ − η\* ≈ 18.99 Gpc. It must also cover d ≥ ℓ − |p(η_e) − x₀| − |x₀′ − x₀| − (rotation-safe margin 2s), where all the corrections together are below 0.1 Gpc. Since 26.9 − 0.1 > 18.99, this is impossible. The conclusion needs only f > 0.70.

10. **Future galaxy pairs, (C2).** Step 5 with η_m = 3.70 Gpc requires η_obs ≥ (26.93 − 0.02)/2 + 3.70 ≈ 17.15 Gpc.
    - The remaining conformal time is then at most about 2.11 Gpc, so a ≳ 2.5.
    - Using t = (2/(3H₀√Ω_Λ)) asinh(√(Ω_Λ/Ω_m) a^(3/2)), the wait is about 1.05/H₀ ≈ 15 Gyr.
    - Since η_obs < η_∞, it never happens if ℓ > 2(19.27 − 3.70) + 0.02 ≈ 31.16 Gpc. I quote 31.3.

11. **Nothing repeated in light, (C3).** Step 5 with η_m = η\* and η_obs < η_∞ is impossible if ℓ > 2(19.27 − 0.28) + 0.02 ≈ 38.0 Gpc. I quote 38.1.

12. **Checks.**
    - ℓ → ∞: the threshold in step 5 is never met, as in simply connected space.
    - f → 1: the budget in (B) goes to zero, leaving only images on the last-scattering surface itself. This is the standard condition ℓ ≤ 2χ\* for matched circles. The circle radius is arccos(ℓ/2χ\*), about 14 degrees at f = 0.97, inside the range covered by published searches.
    - Cubic torus of side L, source at the midpoint of an axis: d₁ = d₂ = L/2, so (A) is saturated.
    - Λ → 0: η_∞ diverges, so the "never" statements disappear.
    - Inflationary pre-phase: η can be very negative there. An inflationary event may then be imaged with a later event on the same worldline, for example in gravitational waves, without violating (A). This is why (B) and (C) are restricted to light emitted after recombination.

## Where the hypothesis is used

Steps 1 to 3 need a nontrivial Γ. Without it there is no second image and no ℓ. Finite ℓ makes the step 5 threshold reachable, so the classes are not vacuous. The fact that Γ acts by isometries moves g from source to observer in step 2. One closed direction is enough.

## Extra inputs

- Flat FLRW with straight comoving null rays: standard, assumed. Strong lensing copies are not topological images. Weak-lensing corrections are neglected as far below the margins used.
- Triangle inequality in E³: standard theorem.
- ΛCDM parameters of step 6: assumed. Constant Λ forever: assumed, needed only for (C).
- Observed light is emitted at η ≥ η\*: assumed. This defines the scope of (B) and (C), and is not needed for (A).
- Matched-circle null result read as ℓ ≥ 0.97 × 2χ\* at our position: assumed empirical input, slightly weaker than the published 98.5 percent figure.
- Source speed β ≤ 0.01 in (B), and our own peculiar speed at most 2 × 10⁻³: assumed, conservative for galaxies and for us.

## Weakest step

The weakest step is the empirical reading ℓ ≥ 0.97 × 2χ\*. It assumes the circle searches cover the isometry that realizes the shortest loop at our position. (A) does not depend on it, and (C1) and the exclusion of double galaxies at z ≤ 15 today need only f > 0.76. The z > 130 figure does depend on it: at f = 0.90 the single-image limit for a comoving source weakens to about z > 21. The statements in (C) also extrapolate constant Λ to the infinite future, and can fail if dark energy decays.

## Check report (separate AI call)
VERDICT: VALID
NOVELTY: NOT FOUND
NOTES:
All steps and numbers below were re-derived by hand. This is a derivation under stated inputs, not a proof. I found no error that breaks a claim. The weaknesses are listed separately.

**Steps 1–4, result (A): correct.**
- Two images are the lifts p(η₁) and g p(η₂) with g ≠ 1. Since g is an isometry, d₂ = |p(η₂) − g⁻¹x₀|.
- The triangle inequality gives d₁ + d₂ ≥ |x₀ − g⁻¹x₀| − |p(η₁) − p(η₂)| ≥ ℓ − β|η₁ − η₂|, using |g⁻¹x₀ − x₀| = |g x₀ − x₀|. Orientation and rotation parts play no role, so screw motions and glide reflections are covered.
- Sharpness: for p = x₀ + t(g x₀ − x₀), d₁ = tℓ and |p − g x₀| = (1 − t)ℓ, so the sum is ℓ.
- Dimensions are consistent (all terms are comoving lengths). Shifting the zero of η changes both sides by the same amount.

**Step 5: correct.** η₁ + η₂ = 2 min + |Δη| ≥ 2η_m + |Δη|. With β < 1 the motion term drops out, giving η_obs ≥ η_m + ℓ/2.

**Step 6: correct.**
- Prefactor 2(4.448)/√0.315 = 15.85.
- η\* = 0.280 and η(z = 15) = 3.70. I took η₀ = 14.16, consistent with the standard χ\* ≈ 13.88.
- A Simpson estimate of the future integral gives 1.1497, so 5.11 Gpc and η_∞ = 19.27.

**Step 7, result (B): correct.**
- The budget is 0.06 × 13.88 = 0.833.
- max δ ≤ 0.841 gives η ≤ 1.121, √(a + a_eq) ≤ 0.0879, z ≈ 133.
- min δ ≤ 0.42 gives z ≈ 287.
- z ≤ 15 pairs: 10.46/13.88 = 0.754.
- At f = 0.90, η ≤ 3.06 gives z ≈ 21.8, so the quoted z > 21 holds.

**Step 8: correct.** |g x₀′ − x₀′| ≥ ℓ − 2s, with 2s = 0.0205 Gpc.

**Step 9, (C1): correct.** 18.99 + 0.1 = 19.09 Gpc, so f > 0.688. The headline "below about 19.3" is a looser necessary condition than step 9 gives. It is imprecise but true.

**Step 10, (C2): correct.**
- η_obs ≥ 17.15 leaves 2.11 Gpc, so a ≈ 2.53.
- 0.8055[asinh(5.93) − asinh(1.475)] ≈ 1.05/H₀ ≈ 15.2 Gyr.
- "Never" needs ℓ > 31.16, below the quoted 31.3.

**Step 11, (C3): correct.** 2(18.99) + 0.02 = 38.0, below the quoted 38.1.

**The three classes: consistent.** For ℓ < 31.1, a source at the segment midpoint from the moved observer reaches the threshold even with loop length ℓ + 2s = 31.12 < 31.14.

**Limits: correct.** ℓ → ∞, f → 1, Λ → 0 and the torus midpoint all behave as stated. arccos(0.97) = 14.07°.

**Attack on the empirical input (weakest step).**
- The published WMAP7 search (1206.2939) covers opening angles 10°–90° and separations 11°–180°. The 14° opening is inside that range.
- I checked whether the minimal g could hide at separation below 11°. It cannot. If θ is the angle at x₀ between g x₀ and g⁻¹x₀, then |g²x₀ − x₀| = 2ℓ sin(θ/2). Γ is torsion-free, so g² ≠ 1 and this length is at least ℓ, forcing θ ≥ 60°. The submission omits this check, but the step passes it.
- Two risks remain inside a declared assumption. I could not confirm from the sources opened that the search tested both circle phases (relevant to glide reflections). Later reviews also quote weaker Planck back-to-back limits and warn about generic topologies: search summaries give R_i > 0.94 χ_rec and about 24 Gpc.

**Use of the hypothesis and separate assumptions.**
- The hypothesis is used: a nontrivial Γ supplies g and finite ℓ.
- E³/Γ narrows the hypothesis, because spherical and hyperbolic quotients are dropped. Flat FLRW is listed under Extra inputs, so this is disclosed. However, "Allowed topologies fall into three classes" and "the hypothesis survives" should say "allowed flat topologies".
- Other separate assumptions, all declared: straight null rays (lensing neglected), ΛCDM parameters, constant Λ forever (C only), emission at η ≥ η\*, f = 0.97, β ≤ 0.01, and own peculiar speed ≤ 2 × 10⁻³. Step 9 needs that speed limit over our galaxy's whole history.

**Triviality.** The core is one triangle inequality, so the depth is modest. The moving-source version, the redshift bound on each image and the Λ-limited future classes are not restatements of the hypothesis.

**What I searched.** Detectability of cosmic topology and injectivity radius; matched-circle limits; COMPACT papers on clones; topology with future light cones, event horizons and seeing our own galaxy. I read search summaries and abstract pages. PDF text extraction failed for gr-qc/0105002 and 2210.11426, so those full texts are unchecked.

**Novelty assessment.** The equal-depth, present-day core is essentially known: a topology is undetectable when the injectivity radius exceeds survey depth, which is step 5 for observation today. Non-observation of galaxy and quasar clones and the ~98.5% bound are also known. I did not find the sum inequality with source motion, the z > 130 / 280 limits, or the future classes (19, 31 and 38 Gpc). NOT FOUND applies to those and is limited by the unread full texts.

**Closest prior work:**
- https://arxiv.org/abs/gr-qc/0105002 (detectability, nearly flat universes)
- https://arxiv.org/abs/gr-qc/0202094
- https://arxiv.org/pdf/gr-qc/0308063
- https://arxiv.org/pdf/0808.1572 (circles in the inflationary limit)
- https://arxiv.org/abs/1206.2939 (98.5% bound)
- https://arxiv.org/abs/2210.11426 (COMPACT; mentions clones of galaxies and quasars)
- https://arxiv.org/abs/2606.24886 (2026 review; abstract only, nothing on future visibility)
- https://arxiv.org/pdf/1310.1245
- https://www.mdpi.com/2218-1997/2/1/1
- https://arxiv.org/pdf/2409.02226

## 9pm verification (separate agent)
VERDICT: VALID
NOVELTY: NOT FOUND
NOTES:
I derived the result independently first, then checked each step. I did all arithmetic by hand and ran no code.

**Steps 1–4, result (A): correct.**
- Two images are h₁p(η₁) and h₂p(η₂). Set g = h₁⁻¹h₂. The observer lift becomes h₁⁻¹x₀, and ℓ is the same there by conjugation.
- Distinct images need g ≠ 1, because a subluminal worldline meets a past light cone only once.
- d₁ + d₂ ≥ ℓ − β|η₁ − η₂| is the triangle inequality plus isometry. It holds for screws and glides.
- Sharpness holds: a source on the segment has d₁ = s and d₂ = ℓ − s. The step-12 torus check is also correct.

**Step 5: correct.** 2η_obs − ℓ ≥ 2η_m + (1 − β)|η₁ − η₂| ≥ 2η_m. Source motion drops out for any β < 1.

**Step 6, numbers.**
- The prefactor 15.85 Gpc, η\* = 0.280 and η(z=15) = 3.700 are confirmed.
- The future integral is 1.1497 by Simpson's rule, so η_∞ − η₀ = 5.114 Gpc.
- For η₀, I used ∫₀¹dx(1 + 2.1746x⁶)^(−1/2) = 0.9093, from the Beta function minus the tail and also by Simpson. This gives η₀ ≈ 14.142 and χ\* ≈ 13.86, against the stated 14.16 and 13.88. The error is about 0.13%, and the text uses "≈".
- I rechecked every quoted conclusion with the corrected values:

| Quantity | Corrected value | Quoted conclusion |
|---|---|---|
| ℓ at f = 0.97 | ≥ 26.89 Gpc | 26.9 (rounds correctly) |
| z ≤ 15 threshold today | f ≤ 0.753 | f > 0.76 |
| C1 requirement | ℓ below about 19.1 Gpc | "below about 19.3", a true necessary condition |
| C2 wait | η_obs ≥ 17.14, a ≈ 2.52, about 15.1 Gyr | about 15 Gyr |
| C2 "never" | ℓ > 31.13 Gpc | 31.3 |
| C3 | ℓ > 37.97 Gpc | 38.1 |
| First class upper edge | 31.11 Gpc with no observer motion | 31.1 |

- Every quoted conclusion survives. The 31.1 edge is tight: it holds without observer motion, but worst-case adverse motion (up to 0.02 Gpc) would move it to about 31.09. It is stated only as "possible for suitably placed sources", so this is cosmetic.

**Step 7, result (B): correct.**
- The bounds max δ ≤ B/(1 − β) and min δ ≤ half the sum both follow.
- z ≥ 133 and z ≥ 287 are confirmed. The f = 0.90 figure is z ≈ 21.8, consistent with "z > 21".
- A 1% Doppler shift still leaves the observed z above 130.

**Steps 8–11, result (C): correct.**
- The shift of ℓ by at most 2s follows from the isometry.
- The self-image corrections (about 0.028 + 0.010 + 0.020 Gpc) are below 0.1 Gpc.
- Redshift is defined through a_emit, which correctly covers images emitted after today.

**Step 12 and the circle input.**
- arccos(0.97) = 14.1°. Vaudrevange et al. searched opening angles 10°–90° and separations 11°–180°, and quote 98.5% of the last-scattering diameter, about 26 Gpc. So f = 0.97 is inside the searched range.
- The 11° separation cut does not hide the shortest loop. If g² ≠ 1, then |gx₀ − g⁻¹x₀| = |g²x₀ − x₀| ≥ ℓ, so the two circle centers are at least 60° apart. Free flat isometry groups are torsion-free, so g² ≠ 1 always.
- The 98.5% "approximately 26 Gpc" is slightly below the 27.3 Gpc obtained with this χ\*. The derivation uses the fraction, which is stated as an assumption and flagged as the weakest step.

**Hypothesis.** It is narrowed to flat E³/Γ, with constant Λ for (C). Both are disclosed as extra inputs. "Never" is conditional on them, and the restriction to light emitted after recombination is stated.

**Dimensions and limits.** All terms are comoving lengths. The limits ℓ → ∞, f → 1 and Λ → 0 behave as stated.

**Counterexamples tried, none found.**
- Screw axis with short |gp − p|: d₁ + d₂ is still at least ℓ.
- Glide reflections.
- Source far from the observer's segment.
- Unequal epochs.
- Images emitted after today.
- Pre-inflation events: excluded by the stated scope.

**Novelty.**
- I searched for detectability of cosmic topology, ghost-image redshift limits, future visibility with Λ, and seeing our own galaxy.
- Known neighbors: "no multiple images if r_inj > χ_obs" (Gomero, Rebouças, Tavakol), which is essentially the step 5 threshold today. One search summary of the discrete-source literature says at least one member of a topological pair may lie at a redshift too high for easy detection. The matched-circle condition ℓ ≤ 2χ\* is also standard.
- I found no statement of the summed conformal-time budget, the z > 130 / z > 280 limits, or the Λ-future classes. The search was not exhaustive, and most papers were seen only as abstracts or search summaries.

Sources:
- [COMPACT, arXiv:2210.11426](https://arxiv.org/abs/2210.11426)
- [Vaudrevange et al., arXiv:1206.2939](https://arxiv.org/abs/1206.2939)
- [Detectability of cosmic topology in flat universes, gr-qc/0202094](https://arxiv.org/html/gr-qc/0202094)
- [gr-qc/0105002](https://arxiv.org/pdf/gr-qc/0105002)
- [gr-qc/0308063](https://arxiv.org/pdf/gr-qc/0308063)
- [Determining the shape of the Universe using discrete sources, astro-ph/0305071](https://arxiv.org/pdf/astro-ph/0305071)
- [Fujii and Yoshii, arXiv:1306.2737](https://ar5iv.arxiv.org/html/1306.2737)
- [The Topology of the Universe, arXiv:2606.24886](https://arxiv.org/abs/2606.24886)
