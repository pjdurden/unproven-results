# Observers at any one small speed through the matter see the quasar and CMB dipoles at every angle from 0 to 180 degrees

- Hypothesis: #59 The cosmological principle is false ([file](../../hypotheses/059-the-cosmological-principle-is-false.md), [Lean](../../formal/H059.lean))
- Date: 2026-12-16
- Status: PROVED IN LEAN from the hypothesis (no extra axioms); Lean also proves a world where the result fails, so the modelling assumptions alone do not give it; not reviewed by a human
- Lean: [059-observers-at-any-one-small-speed-through-the-matter-see-the.lean](059-observers-at-any-one-small-speed-through-the-matter-see-the.lean)

## Result
Work to first order in v/c. An observer finds the hottest point p of the CMB and the richest point q of the quasar counts. The claim is about the angle between p and q on that observer's sky.

There is a threshold speed δ₀ > 0 with the following property. Fix any speed δ between 0 and δ₀ and any angle θ from 0 to 180 degrees. Then some observer, slower than light relative to us and moving at exactly speed δ through the matter frame, has a single hottest CMB point and a single richest quasar point exactly θ apart.

Some of these equally slow observers see the two dipoles aligned, some see them at right angles, and some see them exactly opposite. No size is assumed for the mismatch between the frames, so an arbitrarily small mismatch already produces the full range. In such a universe, the angle between the dipoles seen by one observer is not a property of the universe. It depends on which way that observer happens to move.

The transformation to a moving observer is a modelling definition: velocities add to first order, and the Ellis-Baldwin amplitude stays the same.

## How it follows from the hypothesis
1. Let D = vCMB - vMat. The hypothesis says D is not zero. An observer with velocity b relative to the matter has velocity b + D relative to the CMB.
2. The temperature map of that observer is a constant plus a positive multiple of the inner product of b + D with n. The count map is a constant plus a positive multiple of the inner product of b with n (`tempSeen_eq`, `countSeen_eq`).
3. For a nonzero vector v, the inner product of v with n has exactly one maximum on the sphere, at v/‖v‖ (`inner_lt_pole`). So the two peaks are unique and point along b + D and b, and the angle between them is the angle between these vectors (`angle_poles`).
4. Take δ < ‖D‖. On the sphere ‖b‖ = δ, neither b nor b + D vanishes, so the angle is a continuous function of b there.
5. At b = tD with t = δ/‖D‖, both vectors point along D and the angle is 0. At b = -tD, the vector b + D = (1 - t)D still points along D while b points against it, so the angle is 180 degrees.
6. A sphere in three dimensional velocity space is connected. By the intermediate value theorem every angle in between is attained at the same speed δ (`every_angle`).
7. Taking also δ < c - ‖vMat‖ keeps each such observer slower than light relative to us (`main`).

## Why the hypothesis is needed
If matter and the CMB share a rest frame, then D = 0 and both maps of any observer increase along the same vector. Their unique peaks, when they exist, are the same point of the sky, so the only possible angle is 0. `needs` proves that the result fails in such a world, because no observer there sees the dipoles 180 degrees apart. The mismatch of frames is what makes step 5 possible: it leaves a nonzero CMB velocity that a slow observer cannot cancel, while the direction of the quasar dipole can be turned freely.

```lean
/-- Three dimensional velocity space. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- CMB temperature in direction `n` as seen by an observer moving with velocity `u`
relative to us, to first order in v/c. -/
def tempSeen (w : World) (u : E3) (n : S2) : ℝ :=
  w.cmbTemp n + w.T0 * @inner ℝ _ _ u (n : E3) / w.c

/-- Source counts in direction `n` as seen by an observer moving with velocity `u`
relative to us, to first order in v/c, with the Ellis-Baldwin amplitude. -/
def countSeen (w : World) (u : E3) (n : S2) : ℝ :=
  w.counts n + w.nbar * ((2 + w.x * (1 + w.alpha)) * @inner ℝ _ _ u (n : E3) / w.c)

/-- `p` is the one and only point of the sky where the map `f` is largest. -/
def SolePeak (f : S2 → ℝ) (p : S2) : Prop := ∀ n : S2, n ≠ p → f n < f p

/-- For every small enough speed `δ` and every angle `θ` from 0 to 180 degrees, some observer
slower than light relative to us, moving at speed exactly `δ` relative to the matter frame,
sees the hottest CMB point and the richest source point exactly `θ` apart. -/
def Result (w : World) : Prop :=
  ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
    ∀ θ : ℝ, 0 ≤ θ → θ ≤ Real.pi →
      ∃ u : E3, ‖u‖ < w.c ∧ ‖w.vMat + u‖ = δ ∧
        ∃ p q : S2, SolePeak (tempSeen w u) p ∧ SolePeak (countSeen w u) q ∧
          InnerProductGeometry.angle (p : E3) (q : E3) = θ
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: NOT FOUND
NOTES:

**1. MATCH.**
- `‖w.vMat + u‖ = δ` is the observer's speed relative to the matter frame, and `‖u‖ < w.c` is "slower than light relative to us".
- `SolePeak` gives unique maxima, and the angle between the two peaks is exactly θ.
- The quantifier order (∃δ₀, ∀δ<δ₀, ∀θ∈[0,π], ∃ observer) is the one stated in English.
- The title's "any one small speed" is loose, but the body states the threshold δ₀ correctly.
- The English also says that the boost law is a modelling definition and that the amplitude is held fixed.
- Two things a reader should be told more plainly:
  - δ₀ depends on the world. In the proof it is at most the frame mismatch ‖D‖, where D = vCMB − vMat. For an arbitrarily small mismatch, the full range is therefore guaranteed only for correspondingly tiny speeds.
  - "The angle is not a property of the universe" is interpretation, not part of the Lean statement.

**2. FROM_WILD.**
- The result needs vMat ≠ vCMB, which is the wild claim that matter and the CMB do not share a rest frame.
- If D = 0, both maps of every observer increase along the same vector. Their unique peaks then coincide, only θ = 0 is possible, and the Result is false. The modelling assumptions and known mathematics alone do not give it.
- The hypothesis is not decorative. D ≠ 0 supplies the threshold, the aligned and opposite observers, and the non-vanishing CMB velocity on the small sphere.
- It is not a bare restatement. "Some observer sees misaligned dipoles" would be close to one, but every angle at every fixed small speed also needs the connectedness argument.
- Reservations:
  - The mathematics is elementary: the angle between b and b + D on a small sphere, plus the intermediate value theorem.
  - Within this model the Result is logically equivalent to the Hypothesis, so it adds no independent physical content.
  - The same geometry holds for any two distinct frames. It uses nothing specific to quasars, the size of the anomaly, or the largest scales.
  - It is not a practical test, because we cannot sample observers at other velocities.
  - It is a modest but genuine consequence.

**3. NOVELTY.** I ran three searches: dipole angle versus observer velocity with differing frames; boosted observers and misaligned dipoles in tilted cosmology; and slow observers seeing arbitrary, aligned or anti-aligned dipoles. None returned this statement. "Not found" reflects this limited search, and the vector-addition core would be obvious to a specialist. Closest items:
- [The Cosmological Dipole in Tilted Anisotropic Universes](https://arxiv.org/html/2512.03867v1) treats separate matter and CMB frames, but with boosts roughly along one shared axis. On an automated read of the page, it has no analysis of angle against observer velocity and no 0 to 180 degree claim.
- [Colloquium: The Cosmic Dipole Anomaly](https://arxiv.org/html/2505.23526v1) raises differing rest frames and describes the observed matter dipole as a vector sum. No arbitrary-angle statement was found, but only about the first 100,000 of 181,000 characters were checked.
- [The kinematic contribution to the cosmic number count dipole](https://arxiv.org/html/2503.02470) splits the observed dipole into kinematic and residual parts and reports a 23±5 degree offset for our own observer only (seen in search results, not opened).
- [Galaxy number-count dipole and superhorizon fluctuations](https://arxiv.org/pdf/2207.01569) and [Superhorizon fluctuations and the cosmic dipole problem](https://arxiv.org/pdf/2507.20462) discuss the CMB and number-count dipole mismatch and an intrinsic CMB dipole. The search summaries showed no such theorem (not opened).
- [Dipoles in the Sky](https://arxiv.org/pdf/1205.6476) discusses intrinsic versus kinematic large-scale-structure dipoles. The search summary showed no such theorem (not opened).
