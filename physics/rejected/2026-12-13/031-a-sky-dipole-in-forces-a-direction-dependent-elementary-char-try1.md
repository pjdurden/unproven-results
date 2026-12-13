# A sky dipole in α forces a direction-dependent elementary charge with a fixed antipodal mean

- Hypothesis: #31 Constants of nature vary across space ([file](../../hypotheses/031-constants-of-nature-vary-across-space.md), [Lean](../../formal/H031.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [031-a-sky-dipole-in-forces-a-direction-dependent-elementary-char-try1.lean](031-a-sky-dipole-in-forces-a-direction-dependent-elementary-char-try1.lean)

## Result
Assume the fine-structure constant follows an exact dipole on the sky. Then two things hold in that world:

1. **Fixed antipodal sum.** For every direction n, the sum α(n) + α(−n) is the same. The dipole term cancels between opposite directions, so this pair-average is a single number.
2. **e depends on direction.** If ε₀, ħ and c are held fixed, the elementary charge e(n) = √(4π ε₀ ħ c α(n)) is different in some pair of opposite directions. With all three constants fixed, no choice of their values makes e the same over the whole sky.

## How it follows from the hypothesis
1. Lemma `dot_neg_left`: (−n)·d = −(n·d).
2. Lemma `unit_neg`: if n is a unit direction, so is −n.
3. **Antipodal sum.** Substitute α(n) = α₀(1 + A n·d) and α(−n) = α₀(1 − A n·d). The sum is 2α₀, which does not depend on n. So the sum is the same for any two directions n and m.
4. **Charge variation.** Take the dipole axis d and suppose e(d) = e(−d).
   - Set K = 4π ε₀ ħ c. K is positive, and both α(d) and α(−d) are positive.
   - So both square-root arguments are positive. Squaring gives K α(d) = K α(−d).
   - Cancelling K gives α(d) = α(−d), that is, α₀(1 + A) = α₀(1 − A).
   - Then α₀A = 0. This is impossible because α₀ > 0 and A ≠ 0.

## Why the hypothesis is needed
Take the world where α is the constant 1/137 in every direction. There e(n) = e(−n) for every n, so the second part of Result fails. The direction dependence of e comes only from the nonzero dipole amplitude in the hypothesis.

```lean
/-- In a world `w`: (i) α(n) + α(−n) is the same for every sky direction, and
(ii) the implied elementary charge differs between some pair of opposite directions. -/
def Result (w : World) : Prop :=
  (∀ n m : Fin 3 → ℝ, IsUnit3 n → IsUnit3 m →
      w.alpha n + w.alpha (-n) = w.alpha m + w.alpha (-m)) ∧
  ∃ n : Fin 3 → ℝ, IsUnit3 n ∧ w.charge n ≠ w.charge (-n)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English says what Result says. Part (i) is the claim that α(n)+α(−n) is the same for every n. Part (ii) is that e(n)≠e(−n) for some n. The sentence "no choice of their values makes e the same" is just Result applied to every World, since c, ħ and ε₀ can be any positive reals. One complaint: the title says the dipole "forces" a direction-dependent elementary charge. It only does that because the model makes c, ħ and ε₀ the same in every direction. The body does say "if ε₀, ħ and c are held fixed", so I don't count it as overclaiming. It is still misleading framing.
- **FROM_WILD: NO.** Both parts follow trivially from the setup.
  - Part (i) is a fact about the function α₀(1+A n·d): the dipole term is odd in n and cancels. That is a property of the formula, not physics.
  - Part (ii) holds by definition. Since α = e²/(4πε₀ħc) and the model fixes ε₀, ħ and c, e(n) is a strictly increasing function of α(n). So "α differs between d and −d" just becomes "e differs between d and −d". This restates the hypothesis through a definition. All the physics sits in the modelling choice that c, ħ and ε₀ cannot vary with direction.
  - That choice is a convention, not a result. Only dimensionless combinations are measurable, and a change in α can equally be booked as a change in e, ħ or c. Bekenstein makes exactly this point. So "e depends on direction" is an artefact of the units chosen, not a consequence of the Webb dipole.
  - Because Result is a direct translation of the hypothesis, the "why the hypothesis is needed" argument with the constant-α world is unsurprising.
- **NOVELTY: KNOWN.** Bekenstein's varying-e framework (α̇/α = 2ε̇/ε) and the spatial-variation work by Barrow & O'Toole that builds on it already treat a change in α as a change in e. That α ∝ e² with the other constants fixed is textbook. That a pure dipole is odd under n→−n, so antipodal pairs average to the monopole, is basic spherical-harmonic algebra. It is also how Webb et al. pull the dipole out of the Keck/VLT data.
- Search run: "spatial variation fine-structure constant dipole interpreted as varying electron charge e Bekenstein".
- Verdict: not worth keeping. It is a restatement of the hypothesis plus a units convention, and the wild part does no work.

Sources:
- [Barrow & O'Toole, Spatial Variations of Fundamental Constants (astro-ph/9904116)](https://arxiv.org/pdf/astro-ph/9904116)
- [Bekenstein, on spatial gradients of α / equivalence of varying e, c, ħ (astro-ph/0202129)](https://arxiv.org/pdf/astro-ph/0202129)
- [Cosmological Bounds on Spatial Variations of Physical Constants (astro-ph/0503434)](https://arxiv.org/pdf/astro-ph/0503434)
- [Variations of the Fine Structure Constant in Space and Time (astro-ph/0401631)](https://arxiv.org/pdf/astro-ph/0401631)
- [Bekenstein-model constraints, 2018 (1801.08594)](https://arxiv.org/pdf/1801.08594v1.pdf)
- [Webb et al. 2010 (1008.3907)](https://arxiv.org/abs/1008.3907)
