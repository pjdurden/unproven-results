# The quietest observer in a two-frame universe sees the microwave sky and the quasar sky as exact negatives

- Hypothesis: #59 The cosmological principle is false ([file](../../hypotheses/059-the-cosmological-principle-is-false.md), [Lean](../../formal/H059.lean))
- Date: 2026-12-16
- Status: REJECTED
- Lean: [059-the-quietest-observer-in-a-two-frame-universe-sees-the-micro-try1.lean](059-the-quietest-observer-in-a-two-frame-universe-sees-the-micro-try1.lean)

## Result
Every observer can ask how lopsided the two skies look: the fractional variation of the CMB temperature, and the fractional variation of the source counts. To first order in v/c, an observer moving with velocity `u` relative to us adds `⟨u,n⟩/c` to the first contrast and `D⟨u,n⟩/c` to the second, where `D = 2 + x(1+α)` is the Ellis-Baldwin factor.

There is a strictly positive level `F` and a subluminal velocity `u` (relative to us) such that:

1. **Floor.** Every observer, whatever their velocity, sees a contrast of at least `F` in some direction of at least one of the two skies.
2. **Sharpness and uniqueness.** The observer with velocity `u` never sees more than `F` in either sky, and is the only such observer. The value `F` is actually reached.
3. **Mirror skies.** For this quietest observer the two contrast maps are exact negatives at every point. The CMB is hottest exactly where the sources are sparsest, with equal fractional amplitude.
4. **Not a midpoint.** This observer's speed relative to the matter frame is less than half their speed relative to the CMB frame.

The proof gives `F = D/(1+D) · |vCMB - vMat|/c`. For a single observer moving through a common rest frame, the two dipoles point the same way. Here the least anisotropic view has them exactly opposed.

## How it follows from the hypothesis
Write `Δ = vCMB - vMat`, `k = 1/(1+D)`, so `Dk = 1-k`. The hypothesis says `Δ ≠ 0`.

1. From the observed maps, the contrasts seen by an observer `v` are `⟨vCMB+v, n⟩/c` and `D⟨vMat+v, n⟩/c` (`temp_eq`, `count_eq`).
2. A nonzero vector `a` reaches the value `|a|` against some direction, so a bound over the whole sky is a bound on the norm (`dir`, `norm_bound`).
3. Since `D > 2`, we have `0 < k` and `3k < 1` (`EB_gt`, `exists_k`).
4. Set `u = -(k vCMB + (1-k) vMat)`. Then `vCMB+u = (1-k)Δ` and `vMat+u = -kΔ`. Its norm is below `c` by convexity.
5. At `u` the contrasts are `(1-k)⟨Δ,n⟩/c` and `-Dk⟨Δ,n⟩/c = -(1-k)⟨Δ,n⟩/c`, which are exact negatives bounded by `F = (1-k)|Δ|/c`. This `F` is positive because `Δ ≠ 0`, and it is reached along `Δ`.
6. Floor: for any `v`, the triangle inequality gives `|Δ| ≤ |vCMB+v| + |vMat+v|`. If the first term is below `(1-k)|Δ|`, the second exceeds `k|Δ|`, and multiplying by `D` gives a count contrast above `F`.
7. Uniqueness: if both contrasts stay within `F`, then `|a| ≤ (1-k)|Δ|` and `|a-Δ| ≤ k|Δ|` for `a = vCMB+v`. Expanding `|a-(1-k)Δ|²` shows it is at most 0, so `v = u` (`pin`).
8. The speed comparison is `2k|Δ| < (1-k)|Δ|`, which holds because `3k < 1` and `Δ ≠ 0`.

## Why the hypothesis is needed
If matter and the CMB share a rest frame, the observer at rest in that frame sees both skies perfectly uniform, so no positive floor exists. The theorem `reverse` proves this for every such world, so Result holds exactly when the two frames differ. The theorem `needs` applies it to a world where they coincide.

```lean
/-- The Ellis-Baldwin amplification factor of the number count dipole. -/
def EB (w : World) : ℝ := 2 + w.x * (1 + w.alpha)

/-- Fractional CMB temperature contrast in direction `n`, as seen by an observer moving
with velocity `u` relative to us, to first order in v/c. -/
def tempContrast (w : World) (u : EuclideanSpace ℝ (Fin 3)) (n : S2) : ℝ :=
  w.cmbTemp n / w.T0 - 1 + @inner ℝ _ _ u (n : EuclideanSpace ℝ (Fin 3)) / w.c

/-- Fractional source count contrast in direction `n`, as seen by an observer moving
with velocity `u` relative to us, to first order in v/c. -/
def countContrast (w : World) (u : EuclideanSpace ℝ (Fin 3)) (n : S2) : ℝ :=
  w.counts n / w.nbar - 1 + EB w * @inner ℝ _ _ u (n : EuclideanSpace ℝ (Fin 3)) / w.c

/-- There is a positive anisotropy floor `F` that no observer can beat, a unique observer
who attains it, and for that observer the two skies are exact negatives of each other. -/
def Result (w : World) : Prop :=
  ∃ (F : ℝ) (u : EuclideanSpace ℝ (Fin 3)),
    0 < F ∧ ‖u‖ < w.c ∧
    (∀ v : EuclideanSpace ℝ (Fin 3), ∃ n : S2,
      F ≤ |tempContrast w v n| ∨ F ≤ |countContrast w v n|) ∧
    (∀ n : S2, |tempContrast w u n| ≤ F ∧ |countContrast w u n| ≤ F) ∧
    (∀ v : EuclideanSpace ℝ (Fin 3),
      (∀ n : S2, |tempContrast w v n| ≤ F ∧ |countContrast w v n| ≤ F) → v = u) ∧
    (∀ n : S2, countContrast w u n = - tempContrast w u n) ∧
    (∃ n : S2, tempContrast w u n = F) ∧
    2 * ‖w.vMat + u‖ < ‖w.vCMB + u‖
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:

**MATCH**
- Each of the four English items corresponds to a conjunct of `Result`:
  - Item 1 is the floor over all `v`, together with `0 < F`.
  - Item 2 is the upper bound at `u`, uniqueness, and attainment through `tempContrast w u n = F`.
  - Item 3 is `countContrast = -tempContrast` at every `n`.
  - Item 4 is `2‖vMat+u‖ < ‖vCMB+u‖`. The sign convention is right, since an observer moving at `u` relative to us has velocity `vMat+u` relative to matter.
- `F = D/(1+D)·|vCMB - vMat|/c` is not in `Result`. The text credits it to the proof. It is also the only possible value, because the floor and attainment conditions fix `F`.
- "Quietest" means minimising the larger of the two fractional contrasts. The text makes this clear, but the title does not.

**FROM_WILD**
- In its favour, `Result` is false when the two frames coincide, so the hypothesis is not logically idle. It still fails the test, for these reasons:
  1. **The hypothesis only supplies non-degeneracy.** Set `vMat = vCMB`, `F = 0` and `u = -vCMB`. The floor, sharpness, uniqueness, mirror and attainment clauses all still hold, trivially. Only `0 < F` and the strict `<` in the speed comparison fail. Those two clauses just say `Δ ≠ 0`, where `Δ = vCMB - vMat`.
  2. **It is close to a restatement.** The author's own `reverse` theorem makes `Result` equivalent to `vMat ≠ vCMB`. `Result` is that inequality rewritten as an optimisation statement, with no independent physical consequence.
  3. **The content is elementary geometry plus the modelling assumptions.** The task is to minimise `max(|a|, D|a-Δ|)` over vectors `a`. This is the weighted Chebyshev centre (weighted smallest enclosing ball) of two points. The optimum lies on the segment between them, where the weighted distances are equal.
     - The "mirror skies" follow at once: from a point between the two velocities the displacements are opposite, and the minimax condition equalises the amplitudes.
     - The factor of 2 is just `D > 2`, which comes from `x, α > 0`.
  4. **The mirror effect comes from the chosen criterion.** Anti-alignment holds for every observer strictly between the two frames. Equal amplitude comes only from using the max of the two fractional contrasts. A sum of squares or a noise-weighted criterion would generally pick another observer and lose the exact negatives.
  5. **Nothing is specific to a failed cosmological principle.** The same theorem holds for any two linear dipoles with different zero-velocity points, such as an ordinary bulk flow of a finite survey volume within standard cosmology. It says nothing about dark energy, the observed size of the anomaly, or a new test beyond comparing the two inferred velocities.

**NOVELTY**
- I ran three web searches. They covered an observer velocity minimising both the CMB and number-count dipoles, the claim that no observer sees both skies isotropic, and minimax or equal-and-opposite dipoles with two-fluid motion. I read the search summaries, not the full papers.
- None showed this minimax observer or the mirror-sky statement. This was a limited search, so it does not establish originality.
- The ingredients are known, and the nearest work is:
  - Tilted models with the matter frame boosted relative to the CMB frame: https://arxiv.org/abs/2512.03867 (journal version: https://journals.aps.org/prd/abstract/10.1103/82sh-h3cv)
  - The CMB frame possibly not being the matter rest frame, and the kinematic dipole tension: https://arxiv.org/abs/2111.03616
  - An intrinsic dipole opposing our peculiar velocity: https://arxiv.org/abs/2403.14580
  - The quasar dipole test and the Ellis-Baldwin amplitude: https://arxiv.org/abs/2009.14826
  - A review of the anomaly: https://ora.ox.ac.uk/objects/uuid:b01c918d-2e87-4753-afd2-cd69bb86a302/files/s2n49t3905
  - A CatWISE2020 reassessment: https://arxiv.org/abs/2511.00822

**Verdict:** Not worth keeping as a consequence of the wild hypothesis. It is a correct and neatly packaged two-point minimax exercise, and the hypothesis contributes only `Δ ≠ 0`.
