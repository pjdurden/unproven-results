# No observer sees both the CMB and the matter distribution isotropic

- Hypothesis: #59 The cosmological principle is false ([file](../../hypotheses/059-the-cosmological-principle-is-false.md), [Lean](../../formal/H059.lean))
- Date: 2026-11-28
- Status: REJECTED
- Lean: [059-no-observer-sees-both-the-cmb-and-the-matter-distribution-is-try2.lean](059-no-observer-sees-both-the-cmb-and-the-matter-distribution-is-try2.lean)

## Result
Model an observer moving at velocity v relative to us. To first order in v/c, velocities add, so this observer sees the CMB temperature T0(1 + ⟨vCMB − v, n⟩/c) and the source counts nbar(1 + (2 + x(1+α))⟨vMat − v, n⟩/c).

Result: there is one fixed threshold δ > 0 that holds for every observer, however they move. Each observer can find a sky direction n where the fractional CMB anisotropy is at least δ, or the fractional count anisotropy is at least δ. So there is no cosmic rest frame, and no frame even comes close to one. The proof gives δ = ‖vMat − vCMB‖/(2c). The converse also holds, so this anisotropy floor exists exactly when the two frames differ.

## How it follows from the hypothesis
1. Unit vector lemma: for any nonzero vector a there is a sky direction n with ⟨a, n⟩ = ‖a‖. Take n = a/‖a‖.
2. Fractional contrasts: the boosted CMB contrast T/T0 − 1 equals ⟨vCMB − v, n⟩/c. The boosted count contrast N/nbar − 1 equals K⟨vMat − v, n⟩/c, where K = 2 + x(1+α) ≥ 2.
3. The hypothesis says vMat ≠ vCMB, so d = ‖vMat − vCMB‖ > 0. Set δ = d/(2c) > 0. This δ does not depend on v.
4. For any v, the triangle inequality gives d ≤ ‖vCMB − v‖ + ‖vMat − v‖. So at least one of these two relative velocities has norm at least d/2.
5. If it is vCMB − v, step 1 gives a direction where the CMB contrast is ‖vCMB − v‖/c ≥ δ. Otherwise the same step gives a direction where the count contrast is K‖vMat − v‖/c ≥ ‖vMat − v‖/c ≥ δ, using K ≥ 2.

## Why the hypothesis is needed
Suppose vMat = vCMB. An observer moving at v = vCMB then sees zero contrast in both skies in every direction, so no δ > 0 works. The `needs` theorem shows this in the world with vCMB = vMat = 0, using v = 0. The `reverse` theorem proves it for every world. The floor exists only because the hypothesis gives a nonzero mismatch, and its size is set by ‖vMat − vCMB‖.

```lean
/-- CMB temperature seen by an observer moving with velocity `v` relative to us
(first-order velocity addition). -/
def observerTemp (w : World) (v : EuclideanSpace ℝ (Fin 3)) (n : S2) : ℝ :=
  w.T0 * (1 + @inner ℝ _ _ (w.vCMB - v) (n : EuclideanSpace ℝ (Fin 3)) / w.c)

/-- Source counts seen by an observer moving with velocity `v` relative to us
(first-order Ellis–Baldwin effect). -/
def observerCounts (w : World) (v : EuclideanSpace ℝ (Fin 3)) (n : S2) : ℝ :=
  w.nbar * (1 + (2 + w.x * (1 + w.alpha)) *
    @inner ℝ _ _ (w.vMat - v) (n : EuclideanSpace ℝ (Fin 3)) / w.c)

/-- A uniform anisotropy floor: every observer, whatever their velocity, sees a fractional
anisotropy of at least `δ` in the CMB or in the source counts. -/
def Result (w : World) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ v : EuclideanSpace ℝ (Fin 3), ∃ n : S2,
    δ ≤ |observerTemp w v n / w.T0 - 1| ∨ δ ≤ |observerCounts w v n / w.nbar - 1|
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The headline claim matches `Result`. There is one δ > 0 that works for every boost v, and for each v there is a direction where the CMB contrast or the count contrast is at least δ. But the English goes further than `Result` in three ways. First, it says "the converse also holds" and points to `needs` and `reverse` theorems. Neither appears in `Result` or in the material shown, so that is an extra claim. Second, "no cosmic rest frame, and no frame even comes close to one" is interpretation, not part of the statement. Third, "no observer sees both… isotropic" skips over the setup: v ranges over all of ℝ³, including |v| ≥ c, with no `hv : ‖v‖ < c` restriction. Inside a first-order-in-v/c model that is a modelling flaw. It doesn't affect the existence of δ, but the physical reading is looser than the formal one. Since you said to answer NO when unsure, MATCH is NO.
- **FROM_WILD.** `Result` is a restatement of the hypothesis. `Hypothesis` is vMat ≠ vCMB, which literally says "matter and the CMB do not share a rest frame". `Result` says no single v cancels both linear dipoles. The proof needs only the triangle inequality, ‖vCMB − v‖ + ‖vMat − v‖ ≥ ‖vMat − vCMB‖, plus the fact that a linear functional ⟨a, ·⟩ reaches its maximum ‖a‖ on the unit sphere. The English itself says the converse holds, so `Result` is equivalent to the hypothesis. The disputed part (that the excess quasar dipole is real) adds nothing. The physics sits in the modelling assumptions (`cmb_kinematic`, `counts_ellisBaldwin`), and the hypothesis is only used to produce d > 0. The bound δ = d/(2c) contains no physics, and the factor K ≥ 2 is thrown away.
- **NOVELTY.** This is the basic reasoning behind the Ellis–Baldwin test. If the rest frame read off from the matter dipole differs from the CMB kinematic frame, no observer can remove both dipoles. The Secrest et al. papers and their reviews state this framing directly: either matter and radiation have different rest frames, or there is an intrinsic dipole. Search run: "Ellis Baldwin test no frame where both CMB and matter dipole vanish rest frames differ Secrest".
- **Verdict: not worth keeping.** It is a tautology wearing physics clothing.

Sources:
- [Secrest et al. 2020, arXiv:2009.14826](https://arxiv.org/pdf/2009.14826)
- [Secrest et al. review, arXiv:2501.06450](https://arxiv.org/pdf/2501.06450v1)
- [A Challenge to the Standard Cosmological Model, arXiv:2206.05624](https://arxiv.org/pdf/2206.05624)
- [Response on robustness of the Ellis–Baldwin test, arXiv:2404.07929](https://arxiv.org/pdf/2404.07929v2)
- [arXiv:2505.23526](https://www.arxiv.org/pdf/2505.23526)
- [The Cosmological Dipole in Tilted Anisotropic Universes, arXiv:2512.03867](https://arxiv.org/html/2512.03867v1)
