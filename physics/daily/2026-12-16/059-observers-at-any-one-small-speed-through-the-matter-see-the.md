# Observers at any one small speed through the matter see the quasar and CMB dipoles at every angle from 0 to 180 degrees

- Hypothesis: #59 The cosmological principle is false ([file](../../hypotheses/059-the-cosmological-principle-is-false.md), [Lean](../../formal/H059.lean))
- Date: 2026-12-16
- Status: PROVED IN LEAN from the hypothesis (no extra axioms); Lean also proves a world where the result fails, so the modelling assumptions alone do not give it; not reviewed by a human; Lean rebuild passed at 9pm but the referee DISPUTES its meaning, origin or novelty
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

## 9pm verification (clean Lean rebuild + separate agent)
Clean rebuild, axiom gate and kernel replay passed.

Blind reading:
I'll go through the definitions in order, then say what the final statement amounts to. I read this by hand and did not compile it.

## Bottom line

- The only theorems are `sat` and `notAlways`. They say that some world has `vMat ≠ vCMB` and some world has `vMat = vCMB`.
- `Result` is only a definition. **Nothing in the code proves it, or links it to `Hypothesis`.**
- By my own argument below, `Result w` is true exactly when `vMat ≠ vCMB`, so it is equivalent to `Hypothesis w`.

## `S2` and `World`

`S2` is the set of vectors of Euclidean norm exactly 1 in ℝ³. It is nonempty and infinite.

A `World` consists of:
- real numbers `c, T0, x, alpha, nbar`, all strictly positive
- two vectors `vCMB, vMat` in ℝ³, each of norm strictly less than `c` (either or both may be zero, and they may be equal)
- two functions on the sphere, which must satisfy, for every unit vector n:
  - `cmbTemp n = T0·(1 + ⟨vCMB, n⟩/c)`
  - `counts n = nbar·(1 + A·⟨vMat, n⟩/c)`, where `A = 2 + x(1+alpha)`, so A > 2

Points to note:
- **The functions carry no extra information.** The other fields determine them completely.
- **"First order in v/c" appears only in comments.** The formulas are exact equalities, imposed at all speeds below `c`, with no error term and no smallness assumption.
- **Counts can be negative.** This happens for some n whenever `A‖vMat‖/c > 1`, and nothing forbids it. `cmbTemp` is always positive, because `‖vCMB‖ < c`.
- **`alpha > 0` is a real restriction.** Flat and inverted spectra are excluded.
- **The physics is only in the names.** No matter distribution, sources, noise or rest frames are modelled, only two labelled vectors.

## `Hypothesis w`

This says that the vectors `vMat` and `vCMB` are not equal, and nothing more.
- Any difference counts, however small, including a difference in magnitude with the same direction.
- It does not mention a failure of the cosmological principle, a preferred direction or statistical significance. Those are the docstring's interpretation.

## `mkWorld`, `sat`, `notAlways`

`mkWorld` takes two vectors of norm < 1 and builds the world with all five scalars equal to 1, so A = 4.

- **`sat`**: there exists a world with `vMat ≠ vCMB`. The witness has `vCMB = 0` and `vMat = (1/2, 0, 0)`. Its counts are `1 + 2n₀`, where n₀ is the first coordinate of n. They range from −1 to 3, so **the witness has negative source counts**.
- **`notAlways`**: there exists a world with `vMat = vCMB`. The witness has both equal to zero, so both maps are constant.

Together they show only that `Hypothesis` is neither always false nor always true. They say nothing about our universe.

## `tempSeen`, `countSeen`

For any vector `u`, with no speed limit in these definitions, substituting the world's equations gives:
- `tempSeen w u n = T0·(1 + ⟨vCMB + u, n⟩/c)`
- `countSeen w u n = nbar·(1 + A·⟨vMat + u, n⟩/c)`

Velocities are added as ordinary vectors (Galilean), not relativistically. `‖vCMB + u‖` may be `c` or more, in which case `tempSeen` is zero or negative somewhere.

## `SolePeak f p`

This says that `f n < f p` for every point n other than p, so p is the strict, unique global maximum.
- A constant map has no sole peak, because the sphere has more than one point.
- `tempSeen w u` therefore has a sole peak exactly when `vCMB + u ≠ 0`, located at the normalised `vCMB + u`.
- The same holds for `countSeen w u` with `vMat + u`.

## `Result w`

Literally: there exists a real δ₀ > 0 such that for every real δ with 0 < δ < δ₀, and every real θ with 0 ≤ θ ≤ π, there exists a vector `u` with:
1. `‖u‖ < c`
2. `‖vMat + u‖ = δ`
3. unit vectors p and q, where p is the sole peak of `tempSeen w u`, q is the sole peak of `countSeen w u`, and the angle between p and q is exactly θ.

**Quantifier order.** δ₀ may depend on the world, but not on δ or θ. The observer `u` may depend on both δ and θ. So this is not about one observer seeing many angles, and it says nothing specific about us (`u = 0`).

**Endpoints.** θ = 0 (aligned) and θ = π (exactly opposite) are both required. δ = 0 is excluded, and there the counts map would be constant with no peak.

**What it amounts to.** Put `D = vMat − vCMB` and `m = vMat + u`. Then `‖m‖ = δ`, q points along m, and p points along `m − D`.
- **If D = 0:** p = q for every allowed `u`, so the angle is always 0. Every θ > 0 fails, and `Result w` is **false**.
- **If D ≠ 0:** take δ₀ to be the smaller of `‖D‖` and `c − ‖vMat‖`, which is positive.
  - For δ < δ₀, m is never D, so both peaks exist. Also `‖u‖ ≤ δ + ‖vMat‖ < c`.
  - The angle is π when m points along D and 0 when m points against D. By continuity over the sphere of radius δ, every value between occurs, so `Result w` is **true**.

The values of `T0, nbar, x, alpha` do not affect its truth. Only their positivity matters.

**What "small enough" hides.** δ₀ is not given or bounded in the statement. Any valid δ₀ must be at most `‖D‖`, because θ = π is impossible once δ ≥ `‖D‖`. If the frames barely differ, the claim covers only observers almost at rest in the matter frame.

**What it does not say.** It does not limit the observer's speed relative to the CMB frame, and it says nothing about the size or detectability of either dipole.

## Junk values

None affects the meaning:
- **Division:** the only explicit divisor is `c`, which is strictly positive.
- **Angle:** Mathlib returns π/2 if either vector is zero, but p and q are unit vectors. The angle always lies in [0, π], which matches the range of θ.
- **Other cases:** there is no natural-number subtraction, no empty type and no default value. The range 0 < δ < δ₀ is never empty, so `Result` is not vacuously true.

Referee:
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:

**MATCH**
- The headline, threshold, quantifier order, exact speed δ, slower-than-light condition, unique peaks and closed range 0 to 180 degrees all agree with `Result`.
- The first-order velocity addition and the unchanged Ellis-Baldwin amplitude are disclosed as modelling definitions.
- The headline's "any one small speed" hides that "small" depends on the world. At θ = 180 degrees the statement forces δ₀ ≤ ‖vCMB − vMat‖. The result section never says this; it shows only in step 4 of the derivation.
- "An arbitrarily small mismatch already produces the full range" is therefore true, but only for observers moving through the matter more slowly than the mismatch itself. This is a presentation flaw, not an overclaim.

**FROM_WILD**
- The hypothesis is logically necessary: with D = vCMB − vMat = 0, the only possible angle is 0. Necessity is not enough here, for three reasons.
- **It is close to a restatement.** `Result w` holds exactly when D ≠ 0, so it is equivalent to `Hypothesis w`. Once the maps are unpacked, it says that b and b + D can make any angle when ‖b‖ < ‖D‖. That is elementary vector geometry plus the intermediate value theorem.
- **The cosmology is decorative.** T0, nbar, x and α enter only through their positivity. The same statement holds for any two dipoles tied to any two frames in relative motion.
- **The wild part is not what is used.** The wild claim is a large, anomalous mismatch on the largest scales that breaks the cosmological principle. The formal hypothesis is only exact inequality of two vectors, with no size or scale. Standard cosmology already expects finite source samples to carry a small residual clustering dipole. If that residual is absorbed into the fitted `vMat`, as this model would do, then D ≠ 0 generically without any failure of the cosmological principle. The result does not separate the wild universe from an ordinary one.
- This is a judgement call, since D ≠ 0 is how the authors chose to encode the claim. Under the "if unsure, answer NO" rule it is NO.

**NOVELTY**
- I ran three searches: the angle between the CMB and quasar dipoles as a function of observer velocity; tilted cosmology with boosted observers and dipole alignment; and other observers seeing aligned or anti-aligned dipoles.
- None returned the statement that observers at one fixed small speed see every angle from 0 to 180 degrees.
- The ingredients are standard: the Ellis-Baldwin amplitude, separate matter and CMB frames, and adding kinematic and intrinsic dipoles as vectors.
- https://arxiv.org/html/2512.03867v1 (tilted anisotropic universes) is the closest paper I checked. According to an automated reading of the page, it models a matter-CMB relative boost but does not analyse the angle for other observers.
- https://arxiv.org/abs/2505.23526 (Colloquium: The Cosmic Dipole Anomaly) is the most likely place for a remark of this kind. I could not read its body text because the PDF did not decode, so it remains unchecked.
- These appeared in the results, but I saw only search summaries: https://arxiv.org/html/2511.00822v1 , https://arxiv.org/html/2510.23769 , https://arxiv.org/html/2602.05700 , https://arxiv.org/pdf/2209.12812
- NOT FOUND means only that this limited search did not find it. The statement is simple enough that its absence from the literature may reflect triviality rather than originality.

**Verdict: not worth keeping.** It is a correct and clearly stated exercise in adding velocities, but it adds no physical content beyond "the two frames differ". A version worth keeping would use the size of the mismatch, for example a quantitative bound that fails for a standard-cosmology residual and holds for the claimed 5 sigma excess.
