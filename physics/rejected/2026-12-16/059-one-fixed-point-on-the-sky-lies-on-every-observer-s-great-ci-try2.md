# One fixed point on the sky lies on every observer's great circle from the quasar pole through the CMB hot pole

- Hypothesis: #59 The cosmological principle is false ([file](../../hypotheses/059-the-cosmological-principle-is-false.md), [Lean](../../formal/H059.lean))
- Date: 2026-12-16
- Status: REJECTED
- Lean: [059-one-fixed-point-on-the-sky-lies-on-every-observer-s-great-ci-try2.lean](059-one-fixed-point-on-the-sky-lies-on-every-observer-s-great-ci-try2.lean)

## Result

Every observer, whatever their velocity, can mark two points on their sky: p, where the microwave background is hottest, and q, where distant sources are most numerous. Different observers find these points in different places.

The theorem says there is exactly one direction e on the celestial sphere such that, for every observer slower than light:

- s p = t q + e for some numbers s, t ≥ 0.

Geometrically, draw the great circle from the quasar pole q to the CMB hot pole p and continue past p. The arc arrives at e. All observers' arcs converge on this same point, like meteor trails traced to a single radiant.

The statement uses only the positions of the two poles and no dipole amplitudes. It covers observers at rest in one of the two frames, where one of the skies is uniform and every point of it counts as a pole. Everything is to first order in v/c, as in the model.

## How it follows from the hypothesis

1. An observer moving at u relative to us sees a temperature T0 (1 + a·n/c) with a = vCMB + u. They see counts nbar (1 + D b·n/c) with b = vMat + u and D = 2 + x(1+α) > 0 (`tempSeen_eq`, `countSeen_eq`).
2. A point is therefore a peak of either sky exactly when it maximises a·n or b·n over the sphere (`affine_peak`, `temp_peak`, `count_peak`).
3. If p maximises a·n, then a = |a| p. This follows by testing the direction a/|a| and expanding |a - |a| p|². It also holds when a = 0 (`ray_of_peak`). Likewise b = |b| q.
4. The difference a - b = vCMB - vMat does not depend on u. By the hypothesis it is nonzero, so it defines a direction e = (vCMB - vMat)/|vCMB - vMat|.
5. Dividing |a| p = |b| q + (vCMB - vMat) by |vCMB - vMat| gives s p = t q + e with s, t ≥ 0, for every observer (`cone_core`).
6. For uniqueness, take the observer at rest in the matter frame. Their CMB pole must be e, and their source counts are uniform, so q = -e is an allowed peak. Any other candidate e' then satisfies e' = (s + t) e with s + t ≥ 0. Since both are unit vectors, e' = e (`radiant_unique`).

## Why the hypothesis is needed

If matter and the CMB share a rest frame, the two poles coincide for every observer moving relative to it, so they no longer pick out a great circle. An observer moving slowly along any chosen direction v has p = q = v, and the relation would force e to be a multiple of v. Applying this to two perpendicular directions forces e = 0, which is impossible for a unit vector.

So with a shared frame no convergence point exists at all. The failure already appears for moving observers who see ordinary nonzero dipoles in both skies. This is proved as `reverse`, and `needs` follows from it.

```lean
/-- CMB temperature in direction `n` as seen by an observer moving with velocity `u`
relative to us, to first order in v/c. -/
def tempSeen (w : World) (u : EuclideanSpace ℝ (Fin 3)) (n : S2) : ℝ :=
  w.cmbTemp n + w.T0 * @inner ℝ _ _ u (n : EuclideanSpace ℝ (Fin 3)) / w.c

/-- Source counts in direction `n` as seen by an observer moving with velocity `u`
relative to us, to first order in v/c, with the Ellis-Baldwin amplitude. -/
def countSeen (w : World) (u : EuclideanSpace ℝ (Fin 3)) (n : S2) : ℝ :=
  w.counts n + w.nbar *
    ((2 + w.x * (1 + w.alpha)) * @inner ℝ _ _ u (n : EuclideanSpace ℝ (Fin 3)) / w.c)

/-- `p` is a point of the sky where the map `f` is largest. -/
def IsPeak (f : S2 → ℝ) (p : S2) : Prop := ∀ n : S2, f n ≤ f p

/-- For every observer slower than light, the great circle arc from the richest point `q` of
the source counts through the hottest point `p` of the CMB, continued, arrives at `e`. -/
def Radiant (w : World) (e : S2) : Prop :=
  ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ < w.c →
    ∀ p q : S2, IsPeak (tempSeen w u) p → IsPeak (countSeen w u) q →
      ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧
        s • (p : EuclideanSpace ℝ (Fin 3))
          = t • (q : EuclideanSpace ℝ (Fin 3)) + (e : EuclideanSpace ℝ (Fin 3))

/-- There is exactly one point of the sky on which the arcs of all observers converge. -/
def Result (w : World) : Prop := ∃! e : S2, Radiant w e
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND

NOTES:

**Match**
- The relation s p = t q + e with s, t ≥ 0, the unique e, and the quantification over all ‖u‖ < c and all allowed peaks correspond to what the English claims.
- The degenerate cases work. For an observer at rest in the CMB frame, p is arbitrary and q = -e, so s = 0, t = 1, and any half circle from q ends at e. For an observer at rest in the matter frame, p = e.
- Two caveats, neither changing the verdict:
  - When p and q coincide or are antipodal, the "great circle from q through p" is not defined. The English is then looser than the s, t relation it also states.
  - "Different observers find these points in different places" is commentary. It is not part of Result.
- The transformation law for moving observers (`tempSeen`, `countSeen`) is an added first-order modelling definition. The English says the statement is first order, but does not say that this law is put in by hand.

**From the wild part (a judgement call; unsure resolves to NO)**
- In favour of YES: the hypothesis is logically needed. With a shared frame no radiant exists, according to the submitted `reverse`.
- The content, however, comes from the modelling assumptions. Both dipole vectors shift by the same u under first-order (Galilean) velocity addition, so a - b = vCMB - vMat for every observer. This holds whether or not the frames coincide.
- The hypothesis enters only as "this constant vector is nonzero", which allows it to be normalised to e. Uniqueness is then read off from one chosen observer, the one at rest in the matter frame.
- Since `reverse` gives the converse, Result is equivalent to vMat ≠ vCMB within the model. It re-expresses the hypothesis as "the relative velocity of the two frames has a direction", in the language of sky poles.
- Nothing follows about large-scale anisotropy, dark energy or the size of the dipole excess. The same theorem holds for any two frames in relative motion whose dipoles add linearly.
- The one mildly attractive feature is that the statement uses only pole positions, not amplitudes. That is the elementary fact that a = b + d puts the direction of a on the arc between the directions of b and d.
- It is also not a practical test, because we have only one observer. For a single observer, some e satisfying the relation always exists.

**Novelty**
- I ran three web searches: observer-independent dipole difference and great circles; the matter-frame versus CMB-frame velocity difference; and convergence of dipole poles to a radiant. None returned this exact statement. The search was limited, and I read result summaries, not full papers.
- The ingredients are standard or closely analogous:
  - Quasar dipole versus CMB dipole, with the Ellis–Baldwin amplitude: https://arxiv.org/abs/2009.14826
  - Kinematic dipole tension: https://arxiv.org/pdf/2111.03616
  - Splitting the count dipole into kinematic and residual parts, with a residual direction offset from the CMB dipole: https://arxiv.org/pdf/2503.02470
  - Convergent-point geometry for stellar moving groups, the nearest analogue of the "radiant" picture: https://www.aanda.org/articles/aa/pdf/2012/02/aa18277-11.pdf
- NOT FOUND therefore applies to the packaging. The underlying mathematics is elementary vector addition.

**Recommendation:** do not keep. It is a correct and neatly phrased restatement of "the two frames have a nonzero relative velocity", not a consequence of the cosmological principle failing.
