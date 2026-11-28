# A unique direction of maximal source excess after removing the CMB-predicted dipole

- Hypothesis: #59 The cosmological principle is false ([file](../../hypotheses/059-the-cosmological-principle-is-false.md), [Lean](../../formal/H059.lean))
- Date: 2026-11-28
- Status: REJECTED
- Lean: [059-a-unique-direction-of-maximal-source-excess-after-removing-t-try1.lean](059-a-unique-direction-of-maximal-source-excess-after-removing-t-try1.lean)

## Result
Take the number counts and subtract the kinematic Ellis–Baldwin dipole that an observer moving at the CMB velocity would expect to see. What is left is the residual sky. The residual sky has exactly one direction of maximal source excess. In that direction n on the celestial sphere, the residual counts are strictly larger than in every other direction. The direction is the unit vector along vMat − vCMB. If the two rest frames coincide, the residual is zero everywhere and no direction stands out. The converse therefore also holds: a unique maximum exists exactly when the frames differ.

## How it follows from the hypothesis
1. Residual formula (`residual_eq`). The Ellis–Baldwin form of the counts gives residual(m) = K · ⟨vMat − vCMB, m⟩, where K = nbar(2 + x(1+α))/c.
2. K > 0, because nbar, c, x and α are all positive.
3. Let u = vMat − vCMB. The hypothesis says u ≠ 0, so ‖u‖ > 0 and n₀ = u/‖u‖ is a point on the sphere.
4. ⟨u, n₀⟩ = ‖u‖⁻¹‖u‖² = ‖u‖.
5. For any unit vector m, Cauchy–Schwarz gives ⟨u, m⟩ ≤ ‖u‖. If the two sides were equal, the equality case of Cauchy–Schwarz would give u = ‖u‖ m. Then m = ‖u‖⁻¹(‖u‖ m) = ‖u‖⁻¹ u = n₀. So the inequality is strict for every m ≠ n₀.
6. Multiplying by K > 0 gives residual(m) < residual(n₀) for every m ≠ n₀.

## Why the hypothesis is needed
If vMat = vCMB, step 1 makes the residual zero everywhere. Any candidate maximum n then fails against its antipode −n. The two are distinct points, because −n = n would force ⟨n,n⟩ = −⟨n,n⟩, that is 1 = −1. The world `mkWorld 0 0` is such a case, so `needs` holds. The same argument proves `reverse`.

```lean
/-- Source counts minus the kinematic Ellis–Baldwin dipole predicted from the CMB velocity. -/
def residual (w : World) (n : S2) : ℝ :=
  w.counts n - w.nbar * (1 + (2 + w.x * (1 + w.alpha)) *
    @inner ℝ _ _ w.vCMB (n : EuclideanSpace ℝ (Fin 3)) / w.c)

/-- The residual sky has a unique direction of strictly maximal source excess. -/
def Result (w : World) : Prop :=
  ∃ n : S2, ∀ m : S2, m ≠ n → residual w m < residual w n
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: This is not worth keeping.

1. MATCH: The English says more than `Result`. `Result` only says there is some direction n where the residual is strictly larger than everywhere else. The English adds two things Lean never states:
   - that this direction is the unit vector along vMat − vCMB;
   - a converse: a unique maximum exists exactly when the frames differ.

   Those may be in side lemmas (`reverse`, `needs`), but they are not in `Result`. Also, "maximal source excess" overstates things. The residual is a pure dipole, so one sky direction has an excess and the opposite direction has an equal deficit. That is just a nonzero dipole, not a real "preferred excess."

2. FROM_WILD: The wild part of the hypothesis is the physics: the two rest frames really differ, the evidence is real, and the CP fails. None of that is used. Inside the model the hypothesis is just "the vector u = vMat − vCMB is not zero." The modelling assumptions in `World` force both the CMB temperature and the source counts to be exact dipoles. So the residual is K⟨u, m⟩ with K > 0. A nonzero linear function on the sphere has its unique maximum at u/‖u‖. That is Cauchy–Schwarz and its equality case, nothing more. `Result` is a restatement of the hypothesis ("the residual dipole is nonzero") in the model's own terms. It works the same way for any two vectors, whether they come from cosmology or not. Nothing about dark energy or anisotropy beyond the dipole is derived.

3. NOVELTY: Testing whether the matter dipole matches the CMB-kinematic dipole is the Ellis–Baldwin test itself (Ellis & Baldwin 1984). Secrest et al. report exactly a residual dipole direction about 27° from the CMB dipole. Any nonzero residual dipole picks out an axis, and that is textbook. Search: "Ellis-Baldwin test residual dipole direction matter CMB rest frame quasar dipole Secrest".

Sources:
- [Secrest et al. 2020, arXiv:2009.14826](https://arxiv.org/pdf/2009.14826)
- [ar5iv version](https://ar5iv.labs.arxiv.org/html/2009.14826)
- [Theoretical systematics, arXiv:2212.04925](https://arxiv.org/pdf/2212.04925)
- [arXiv:2501.06450](https://arxiv.org/pdf/2501.06450v1)
- [Testing the CP with quasars, arXiv:2606.00551](https://arxiv.org/pdf/2606.00551)
- [A&A 708, A307 (2026)](https://www.aanda.org/articles/aa/epub2/2026/04/aa56955-25/aa56955-25.epub)
