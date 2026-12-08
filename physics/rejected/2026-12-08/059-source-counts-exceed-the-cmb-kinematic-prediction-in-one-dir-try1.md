# Source counts exceed the CMB-kinematic prediction in one direction and fall short in another

- Hypothesis: #59 The cosmological principle is false ([file](../../hypotheses/059-the-cosmological-principle-is-false.md), [Lean](../../formal/H059.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [059-source-counts-exceed-the-cmb-kinematic-prediction-in-one-dir-try1.lean](059-source-counts-exceed-the-cmb-kinematic-prediction-in-one-dir-try1.lean)

## Result
Take any world in which matter and the CMB have different rest frames. Use the CMB temperature dipole to predict the radio-source or quasar counts under the standard assumption that the count dipole is purely kinematic:

N_pred(n) = n̄ (1 + (2 + x(1+α)) (T(n)/T0 − 1)).

Then there is a direction on the sky where the observed counts are strictly above this prediction. There is also a direction where they are strictly below it. So no choice of direction can make the CMB-based kinematic model reproduce the counts over the whole sky. The residual is a real dipole with a hot pole and a cold pole. The converse also holds: if such directions exist, the two rest frames differ.

## How it follows from the hypothesis
1. **Residual identity (`resid`).** The kinematic CMB law gives T(n)/T0 − 1 = ⟨v_CMB, n⟩/c. The Ellis–Baldwin law gives the counts. Subtracting the two, for every direction n:
   counts(n) − N_pred(n) = n̄ (2 + x(1+α)) ⟨v_Mat − v_CMB, n⟩ / c.
2. Under the hypothesis, u = v_Mat − v_CMB is not zero, so ‖u‖ > 0.
3. The unit vector n₊ = u/‖u‖ lies on the celestial sphere, and so does its antipode n₋ = −n₊.
4. ⟨u, n₊⟩ = ‖u‖⁻¹‖u‖² > 0, and ⟨u, n₋⟩ = −⟨u, n₊⟩ < 0.
5. The prefactor n̄ (2 + x(1+α))/c is positive because n̄, x, α and c are all positive. So the residual is positive at n₊ and negative at n₋. That is the excess and the deficit.

## Why the hypothesis is needed
If v_Mat = v_CMB, the residual identity gives a residual of zero in every direction. The CMB-kinematic prediction then matches the counts exactly everywhere, and Result fails. The world `mkWorld 0 0` is an example of this. Because of this, Result is equivalent to the hypothesis, and `reverse` proves the converse direction.

```lean
/-- Source counts predicted from the CMB temperature map, assuming the count dipole is
purely kinematic with the CMB velocity (Ellis–Baldwin amplitude). -/
def kinPred (w : World) (n : S2) : ℝ :=
  w.nbar * (1 + (2 + w.x * (1 + w.alpha)) * (w.cmbTemp n / w.T0 - 1))

/-- Somewhere the counts exceed the CMB-kinematic prediction, and somewhere they fall short. -/
def Result (w : World) : Prop :=
  ∃ n m : S2, kinPred w n < w.counts n ∧ w.counts m < kinPred w m
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**MATCH.** The Lean `Result` says only that there are directions n and m on the sky where the counts are above the CMB-kinematic prediction at n and below it at m. The English text claims more than that:
- It says "the converse also holds" and that Result is "equivalent to the hypothesis", citing a theorem `reverse`. That theorem isn't in the material given. Lean checked only Hypothesis → Result.
- It says the residual "is a real dipole with a hot pole and a cold pole." `Result` has no dipole structure, and it doesn't say n and m are antipodal. That fact comes from the proof, not from the statement.
- "No choice of direction can make the CMB-based kinematic model reproduce the counts" is a loose way of saying `Result`.

These extra claims are why the answer is NO.

**FROM_WILD.** The result is a restatement of the hypothesis and adds nothing.
- Both laws are built into `World` as modelling axioms: the kinematic CMB dipole and the Ellis–Baldwin count law. Together they make the residual exactly n̄·(2 + x(1+α))·⟨v_Mat − v_CMB, n⟩/c. That is a linear function of n with a positive prefactor.
- The step "a nonzero linear functional on S² takes both signs" is basic linear algebra, using n and −n.
- So `Result` is just `vMat ≠ vCMB` restated through a definition. The "wild" part, a special direction or a breakdown of FLRW, plays no role. Only frame non-coincidence is used, and the modelling assumptions do all the work.
- The physics is also trivial. "Counts differ from the kinematic prediction when the matter dipole ≠ the CMB dipole" is the definition of the Ellis–Baldwin test.

**NOVELTY.** This is the standard Ellis & Baldwin (1984) test, as used by Secrest et al. 2021. They compare the observed count dipole to the amplitude (2 + x(1+α))·v/c predicted from the CMB velocity. The reported "~2× excess" is exactly this residual being nonzero. Nothing new is formalised here.

Searches: "Ellis Baldwin test quasar dipole CMB kinematic prediction excess Secrest 2021".
- [Secrest et al. 2021, arXiv:2009.14826](https://arxiv.org/pdf/2009.14826) ([ar5iv](https://ar5iv.labs.arxiv.org/html/2009.14826)): CatWISE quasar dipole about twice the kinematic expectation, 4.9σ.
- [arXiv:2206.05624](https://pdf.arxiv.org/pdf/2206.05624): sets out the Ellis–Baldwin amplitude formula.
- [arXiv:2511.00822](https://arxiv.org/pdf/2511.00822v1): reanalysis puts the excess at 3.63σ.
- [arXiv:2606.00551](https://arxiv.org/pdf/2606.00551): DESI DR1 quasars are consistent with a purely kinematic dipole.
- [ORA Oxford](https://ora.ox.ac.uk/objects/uuid:a11a9b35-fd3c-45a0-a512-366e410fc8a1): follow-up reporting more than 5σ.

**Verdict:** don't keep it. The result is a tautology inside the model's definitions. The English oversells it with a converse that wasn't checked and a "dipole" claim that isn't in the statement. And it's the textbook Ellis–Baldwin test.
