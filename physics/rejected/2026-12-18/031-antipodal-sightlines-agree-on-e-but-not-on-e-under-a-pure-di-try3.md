# Antipodal sightlines agree on e² but not on e under a pure α dipole

- Hypothesis: #31 Constants of nature vary across space ([file](../../hypotheses/031-constants-of-nature-vary-across-space.md), [Lean](../../formal/H031.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [031-antipodal-sightlines-agree-on-e-but-not-on-e-under-a-pure-di-try3.lean](031-antipodal-sightlines-agree-on-e-but-not-on-e-under-a-pure-di-try3.lean)

## Result
Take a world whose elementary charge is read off from α in each sky direction, using e(n) = √(4π ε₀ ħ c α(n)). Look at back-to-back sightlines n and −n. Two things then hold:

1. **e² is uniform.** There is a constant Q > 0 with e(n)² + e(−n)² = Q for every sky direction n.
2. **e is not uniform.** The antipodal charge sum S(n) = e(n) + e(−n) has a maximum value E. Some direction reaches E, and some other direction falls strictly below it.

So a pure dipole in α is not a pure dipole in e. Adding up back-to-back sightlines removes all anisotropy from e². It does not remove it from e: what remains is an even, axis-type anisotropy that survives the antipodal sum. Fitting a dipole to α and fitting one to e are therefore not equivalent models. In the proof, the maximum E = 2√(4π ε₀ ħ c α₀) is reached on the great circle perpendicular to the dipole axis, and S drops strictly below E on the axis itself.

## How it follows from the hypothesis
1. Write K = 4π ε₀ ħ c, which is positive. Then e(n) = √(K α(n)) by definition.
2. Flipping a direction flips the dot product: (−n)·d = −(n·d), and −n is again a unit vector.
3. Apply the dipole law to n and to −n, with t = n·d:
   - e(n) = √(Kα₀(1 + At))
   - e(−n) = √(Kα₀(1 − At))
   - Both radicands are positive because α > 0 on unit directions.
4. Squaring and adding gives e(n)² + e(−n)² = 2Kα₀, the same for every n. This is part 1, with Q = 2Kα₀.
5. Lemma for z > 0 and x = √(z(1+u)), y = √(z(1−u)): the identity (2√z)² − (x+y)² = (x−y)² holds. So x + y ≤ 2√z, with strict inequality when u ≠ 0, because then x ≠ y.
6. With z = Kα₀ and u = At, step 5 gives S(n) ≤ E for every n.
7. A unit vector m perpendicular to d always exists:
   - If d₀ = d₁ = 0, take m = (1, 0, 0).
   - Otherwise take m = (−d₁, d₀, 0)/r with r = √(d₀² + d₁²).
   - At m we have t = 0, so S(m) = 2√(Kα₀) = E. The maximum is reached.
8. At n = d we have u = A·(d·d) = A ≠ 0, so step 5 gives S(d) < E.

## Why the hypothesis is needed
In a world where α is the same in every direction (α = 1/137), the charge e(n) is the same in every direction too. Then S(n) is constant, so no direction can fall strictly below the maximum and part 2 fails. This is `needs`. The proof uses the hypothesis in three ways:
- the exact dipole form gives the equal-and-opposite shifts ±At;
- A ≠ 0 gives the strict drop along the axis;
- the axis d is used to build the perpendicular direction where the maximum is reached.

```lean
/-- Sum of the elementary charges inferred along two antipodal sightlines. -/
def antipodalCharge (w : World) (n : Fin 3 → ℝ) : ℝ := w.charge n + w.charge (-n)

/-- Antipodal pairs agree on e² + e², but the antipodal sum of e itself has a
maximum that is attained in some direction and missed strictly in another. -/
def Result (w : World) : Prop :=
  (∃ Q : ℝ, 0 < Q ∧ ∀ n, IsUnit3 n → w.charge n ^ 2 + w.charge (-n) ^ 2 = Q) ∧
  (∃ E : ℝ, (∀ n, IsUnit3 n → antipodalCharge w n ≤ E) ∧
    (∃ n, IsUnit3 n ∧ antipodalCharge w n = E) ∧
    (∃ n, IsUnit3 n ∧ antipodalCharge w n < E))
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
**MATCH.** The title says "Antipodal sightlines agree on e²", and that is false. Under the dipole, e(n)² = Kα₀(1+At) and e(−n)² = Kα₀(1−At). These differ whenever t ≠ 0. Result only states that the *sum* e(n)² + e(−n)² is constant. The heading "e² is uniform" overclaims in the same way. The English also adds claims that Result does not contain: that E = 2√(Kα₀), that the maximum is reached on the whole great circle perpendicular to d, that the minimum is on the axis, and that "fitting a dipole to α and fitting one to e are not equivalent models". Those are proof details or interpretation, not the theorem. The numbered parts 1 and 2 roughly match Result, but the headline and the framing do not.

**FROM_WILD.** Without the physics labels, Result is two facts:
- (a) For any function f(t) = c(1+At), the sum f(t) + f(−t) is constant.
- (b) √(1+u) + √(1−u) < 2 for u ≠ 0. This is strict concavity of √, i.e. AM-QM.

Both are elementary. The hypothesis only contributes the functional form α = α₀(1 + A n·d), and the proof just plugs that form in. The physics of the claim plays no part: varying constants, observational evidence, and the equivalence-principle consequences are all unused. The bridge e = √(4πε₀ħcα) is a modelling definition. It also quietly treats ε₀, ħ and c as fixed while e varies. That choice of units/convention is not physical: only the dimensionless α can be observed varying (Duff; Tobar, hep-ph/0306230). So the punchline "a dipole in α is not a dipole in e" is a statement about an unmeasurable, convention-dependent quantity. To first order in A ≈ 10⁻⁵, e is still a pure dipole. The "even anisotropy" is O(A²) ≈ 10⁻¹⁰, which is far below any measurement. The "needs" argument (constant α breaks part 2) only shows that A ≠ 0 is used. It does not show that the result has any non-trivial content.

**NOVELTY.** The underlying math is textbook (Taylor expansion of √(1+x), concavity). One standard search found no paper stating this exact antipodal e-sum observation. That is unsurprising, because it is physically empty. The issue that "which dimensionful constant varies" can't be decided is well known. I mark it KNOWN because the content is standard math plus a well-known point about conventions.

Verdict: discard.

Sources:
- [Webb et al. 2010, arXiv:1008.3907](https://arxiv.org/abs/1008.3907)
- [Tobar, hep-ph/0306230 (only dimensionless α is observable)](https://arxiv.org/abs/hep-ph/0306230v4)
- [Shaw, hep-th/0509093](https://arxiv.org/pdf/hep-th/0509093)
- [arXiv:1409.7273 (varying α via μ₀ vs. via charge is the same)](https://arxiv.org/pdf/1409.7273)
- [Stadnik, arXiv:2010.01798](https://arxiv.org/pdf/2010.01798)
- [Cosmology Intertwined review, arXiv:2203.06142](https://arxiv.org/pdf/2203.06142)
