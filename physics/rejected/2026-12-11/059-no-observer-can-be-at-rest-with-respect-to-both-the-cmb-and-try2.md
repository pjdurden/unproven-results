# No observer can be at rest with respect to both the CMB and the matter

- Hypothesis: #59 The cosmological principle is false ([file](../../hypotheses/059-the-cosmological-principle-is-false.md), [Lean](../../formal/H059.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [059-no-observer-can-be-at-rest-with-respect-to-both-the-cmb-and-try2.lean](059-no-observer-can-be-at-rest-with-respect-to-both-the-cmb-and-try2.lean)

## Result
Take any observer, moving with any velocity u relative to us, and work to first order in v/c. Each of the two skies changes by its own kinematic law under that boost:

- the CMB temperature by T0·⟨u,n⟩/c;
- the source counts by nbar·K·⟨u,n⟩/c, where K = 2 + x(1+α) is the Ellis–Baldwin coefficient.

For each sky, divide out the kinematic coefficient. This gives two numbers in units of velocity over c:

- βCMB(u,n) = T'(n)/T0 − 1;
- βcount(u,n) = (N'(n)/nbar − 1)/K.

The Result says there is one fixed direction n on the sky and one ε > 0 such that, for every observer velocity u,

|βCMB(u,n)| + |βcount(u,n)| ≥ ε.

In words: no change of frame can make both skies isotropic. There is a floor on the combined anisotropy that every observer sees, it is reached along the same axis for all observers, and its size is set by ‖vMat − vCMB‖/c.

## How it follows from the hypothesis
1. Substitute the kinematic CMB law into the boosted temperature. This gives βCMB(u,n) = (⟨vCMB,n⟩ − ⟨u,n⟩)/c (`cmbBeta_eq`).
2. Substitute the Ellis–Baldwin law into the boosted counts and divide by K. K > 0 because x, α > 0. This gives βcount(u,n) = (⟨vMat,n⟩ − ⟨u,n⟩)/c (`countBeta_eq`).
3. The hypothesis gives Δ = vMat − vCMB ≠ 0, so ‖Δ‖ > 0 and n = Δ/‖Δ‖ lies on the celestial sphere (`unitOf`). For this n, ⟨Δ,n⟩ = ‖Δ‖ (`inner_unit`), so ⟨vMat,n⟩ − ⟨vCMB,n⟩ = ‖Δ‖.
4. The observer's own term ⟨u,n⟩/c appears in both betas and cancels in their difference: βcount − βCMB = ‖Δ‖/c whatever u is. Since b − a ≤ |a| + |b|, the sum of the absolute values is at least ε = ‖Δ‖/c > 0 for every u (`abs_sum_ge`).

## Why the hypothesis is needed
If vMat = vCMB, an observer moving with u = vCMB sees βCMB = βcount = 0 in every direction, so no positive ε can work. `needs` checks this for the world with vMat = vCMB = 0 and u = 0. `reverse` proves the converse in general, so inside this model the Result is equivalent to the hypothesis. What the Result adds is the observer-independent form: there is one fixed axis and an explicit amplitude ‖vMat − vCMB‖/c below which the combined anisotropy cannot be pushed, by any choice of frame.

```lean
/-- Ellis–Baldwin kinematic coefficient 2 + x(1+α). -/
def kEB (w : World) : ℝ := 2 + w.x * (1 + w.alpha)

/-- CMB temperature seen by an observer boosted by `u` relative to ours (first order in v/c). -/
def cmbSeen (w : World) (u : EuclideanSpace ℝ (Fin 3)) (n : S2) : ℝ :=
  w.cmbTemp n - w.T0 * (@inner ℝ _ _ u (n : EuclideanSpace ℝ (Fin 3)) / w.c)

/-- Source counts seen by an observer boosted by `u` relative to ours (first order in v/c). -/
def countsSeen (w : World) (u : EuclideanSpace ℝ (Fin 3)) (n : S2) : ℝ :=
  w.counts n - w.nbar * kEB w * (@inner ℝ _ _ u (n : EuclideanSpace ℝ (Fin 3)) / w.c)

/-- Velocity-equivalent CMB anisotropy in direction `n` for the boosted observer. -/
def cmbBeta (w : World) (u : EuclideanSpace ℝ (Fin 3)) (n : S2) : ℝ :=
  cmbSeen w u n / w.T0 - 1

/-- Velocity-equivalent count anisotropy in direction `n` for the boosted observer. -/
def countBeta (w : World) (u : EuclideanSpace ℝ (Fin 3)) (n : S2) : ℝ :=
  (countsSeen w u n / w.nbar - 1) / kEB w

/-- There is a fixed sky direction and a positive floor such that every observer, whatever
their velocity, sees combined CMB plus count anisotropy along it of at least that floor. -/
def Result (w : World) : Prop :=
  ∃ n : S2, ∃ ε : ℝ, 0 < ε ∧
    ∀ u : EuclideanSpace ℝ (Fin 3), ε ≤ |cmbBeta w u n| + |countBeta w u n|
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
**Match.** The core English statement matches `Result`: there is one fixed direction n and one ε > 0 such that |βCMB| + |βcount| ≥ ε for every u. But the English says more than `Result` does in two places. First, "its size is set by ‖vMat − vCMB‖/c" is not in `Result`. `Result` only says some ε > 0 exists. The value ‖Δ‖/c comes from the proof, not the statement. Second, "this is the floor every observer sees" suggests a sharp lower bound, and `Result` does not say ε is the best possible. The "What the Result adds … explicit amplitude" paragraph repeats this overclaim. Taken strictly ("no more"), that is NO.

**From wild.** Inside the model, `Result` is just the hypothesis restated. Each sky's kinematic law is a modelling assumption, and it makes the velocity-equivalent anisotropy affine in u: β_X(u,n) = ⟨v_X − u, n⟩/c. Saying no u zeroes both is the same as saying vMat ≠ vCMB, and the authors admit as much (`reverse` proves the converse, so the two are equivalent). The witness direction n = Δ/‖Δ‖ and the bound b − a ≤ |a| + |b| are elementary algebra. The physics does no work. Dividing by K is defined to undo the Ellis–Baldwin coefficient, so x, α and the "Ellis–Baldwin" label are decorative. The only content left is: two different vectors cannot both equal u. That makes the wild part a trivial restatement, not a premise with consequences. It also says nothing about the "if true" part, the collapse of dark energy inference.

**Novelty.** "Matter and CMB rest frames differ, so no observer sees both skies isotropic" is the standard way the Ellis–Baldwin test is framed. Ellis & Baldwin (1984) introduced it, and Secrest et al. state it explicitly: the source dipole should vanish in the CMB frame if the cosmological principle holds. Search: "Ellis Baldwin test quasar dipole CMB dipole rest frames do not coincide Secrest". Hits include Secrest et al. 2021 (D = [2 + x(1+α)]β, quasar dipole about 2× the kinematic expectation, about 4.9σ) and later reassessments that dispute its significance.
- https://arxiv.org/abs/2009.14826 (also https://ar5iv.labs.arxiv.org/html/2009.14826)
- https://arxiv.org/pdf/2206.05624 (Secrest et al. 2022, "A Challenge to the Standard Cosmological Model")
- https://arxiv.org/pdf/2511.00822 (CatWISE2020 dipole reassessment)
- https://arxiv.org/pdf/2606.00551 ("Testing the cosmological principle with quasars")
- https://arxiv.org/pdf/2501.06450v1

**Verdict.** Not worth keeping. The result is the hypothesis rewritten through a linear change of variables, and its English summary overstates it by claiming a sharp amplitude that the theorem does not contain.
