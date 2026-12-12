# The kinematic Ellis–Baldwin test has a nonzero residual dipole whose peak value is (2 + x(1+α))|v_Mat − v_CMB|/c

- Hypothesis: #59 The cosmological principle is false ([file](../../hypotheses/059-the-cosmological-principle-is-false.md), [Lean](../../formal/H059.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [059-the-kinematic-ellis-baldwin-test-has-a-nonzero-residual-dipo-try1.lean](059-the-kinematic-ellis-baldwin-test-has-a-nonzero-residual-dipo-try1.lean)

## Result

Rescale the CMB temperature by the Ellis–Baldwin factor D = 2 + x(1+α). This gives the count fluctuation the matter would show if its dipole were purely kinematic and the CMB velocity explained it. Subtract that from the observed count fluctuation. Call the result the residual:

R(n) = (N(n)/N̄ − 1) − D (T(n)/T₀ − 1).

If matter and the CMB do not share a rest frame, then some direction n* on the sky satisfies all of the following:
- R(n*) > 0.
- R(n*) = D ‖v_Mat − v_CMB‖ / c.
- R(n*) is the largest value of |R| on the sky: |R(m)| ≤ R(n*) for every direction m.

So the standard test, which checks whether the radio or quasar dipole matches the CMB dipole, must fail. It fails as a true dipole that peaks along the relative velocity, and its peak size is fixed by the frame mismatch.

## How it follows from the hypothesis

1. (`ebAmp_pos`) Since x > 0 and α > 0, D = 2 + x(1+α) > 0.
2. (`residual_eq`) Substitute the kinematic CMB law and the Ellis–Baldwin counts law. The monopoles N̄ and T₀ cancel, and so does the 1. What remains is R(n) = D⟨v_Mat − v_CMB, n⟩/c, so the residual is a pure dipole along the relative velocity u = v_Mat − v_CMB.
3. (`main`) The hypothesis says u ≠ 0, so ‖u‖ > 0. That means n* = u/‖u‖ is a unit vector and therefore a point on the sky.
4. ⟨u, n*⟩ = ‖u‖⁻¹‖u‖² = ‖u‖, so R(n*) = D‖u‖/c. This is positive by step 1 together with c > 0 and ‖u‖ > 0.
5. For any direction m, Cauchy–Schwarz gives |⟨u, m⟩| ≤ ‖u‖‖m‖ = ‖u‖. So |R(m)| = D|⟨u, m⟩|/c ≤ D‖u‖/c = R(n*).

## Why the hypothesis is needed

If v_Mat = v_CMB, step 2 gives R ≡ 0 in every direction, so no direction has R > 0. The Lean proof uses the world with both velocities equal to zero (`needs`). The converse also holds (`reverse`): a strictly positive residual anywhere forces the frames to differ. The Result is therefore equivalent to the hypothesis, but it is stated purely in terms of what you observe: temperature maps and source counts.

```lean
/-- The Ellis–Baldwin amplification factor `2 + x(1+α)`. -/
def ebAmp (w : World) : ℝ := 2 + w.x * (1 + w.alpha)

/-- Residual of the kinematic test: observed count fluctuation minus the count fluctuation
predicted from the CMB temperature fluctuation if matter shared the CMB frame. -/
def residual (w : World) (n : S2) : ℝ :=
  (w.counts n / w.nbar - 1) - ebAmp w * (w.cmbTemp n / w.T0 - 1)

/-- Some sky direction has a strictly positive residual, of size `D ‖vMat - vCMB‖ / c`,
and no direction has a residual of larger magnitude. -/
def Result (w : World) : Prop :=
  ∃ n : S2, 0 < residual w n ∧
    residual w n = ebAmp w * ‖w.vMat - w.vCMB‖ / w.c ∧
    ∀ m : S2, |residual w m| ≤ residual w n
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** Result says only three things: some direction n* has a positive residual, that residual equals D‖v_Mat − v_CMB‖/c, and no direction has a larger |residual|. The English goes further. It says the test "fails as a true dipole that peaks along the relative velocity," and the headline calls it a "residual dipole." Result never says the residual is a dipole, i.e. R(n) = D⟨u,n⟩/c everywhere. It also never says n* lies along u = v_Mat − v_CMB. Both facts appear only in the proof sketch (`residual_eq`, the choice n* = u/‖u‖), not in the Result statement. The English also leans on "kinematic" interpretation and on the test "must fail," which Result doesn't state. That is overclaiming, so NO.
- **FROM_WILD:** The Result doesn't depend on the wild claim. It follows from the model's own definitions plus u ≠ 0:
  - The World structure builds in both laws, the first-order kinematic CMB law and the Ellis–Baldwin counts law.
  - Subtracting them gives R(n) = D⟨u,n⟩/c by algebra.
  - The maximum at u/‖u‖ is Cauchy–Schwarz.
  
  The submission admits (`reverse`) that Result is *equivalent* to the hypothesis. So it is a restatement of "the two frames differ" in observable terms, not a consequence of anisotropy. The hypothesis is a single ≠ that is used only to make ‖u‖ > 0. Nothing about large-scale anisotropy, dark energy or how the cosmological principle fails is involved.
- **NOVELTY:** This is exactly the textbook Ellis–Baldwin consistency test (1984). Its amplitude D = [2 + x(1+α)]v/c is the standard formula. Comparing the matter dipole with the CMB dipole and reading any mismatch as a frame difference is precisely what Secrest et al. did. Nothing new is derived. Search: one query, "Ellis-Baldwin test residual dipole matter CMB rest frame difference."
- **Verdict:** Not worth keeping. It is a restatement of the hypothesis dressed up as the test it comes from, and the English overstates what was proved.
- **Sources:**
  - [Secrest et al. 2020, arXiv:2009.14826](https://ar5iv.labs.arxiv.org/html/2009.14826)
  - [Forty years of the Ellis–Baldwin test, arXiv:2501.06450](https://arxiv.org/pdf/2501.06450v1)
  - [Guandalin et al., arXiv:2212.04925](https://arxiv.org/pdf/2212.04925)
  - [Bonnefous, arXiv:2602.05700](https://arxiv.org/pdf/2602.05700)
  - [Tilted anisotropic universes, arXiv:2512.03867](https://arxiv.org/pdf/2512.03867)
  - [A&A 2026 DESI study](https://www.aanda.org/10.1051/0004-6361/202556955)
