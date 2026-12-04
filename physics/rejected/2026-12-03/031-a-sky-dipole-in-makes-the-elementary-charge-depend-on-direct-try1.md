# A sky dipole in α makes the elementary charge depend on direction, while the sum of e² over opposite directions stays fixed

- Hypothesis: #31 Constants of nature vary across space ([file](../../hypotheses/031-constants-of-nature-vary-across-space.md), [Lean](../../formal/H031.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [031-a-sky-dipole-in-makes-the-elementary-charge-depend-on-direct-try1.lean](031-a-sky-dipole-in-makes-the-elementary-charge-depend-on-direct-try1.lean)

## Result
In any model universe where α follows the reported dipole, two things hold together:

1. **The elementary charge depends on direction.** There is a direction n on the sky where the charge inferred from absorbers differs from the charge inferred in the opposite direction −n.
2. **One combination does not.** The quantity e(n)² + e(−n)², the sum of the squared charges inferred along a line of sight and its opposite, is the same constant for every direction on the sky.

So you cannot tell the dipole apart from a constant α by pairing antipodal absorbers and summing their squared charges. The dipole only shows up in differences across the sky, never in antipodal sums.

## How it follows from the hypothesis
1. Flipping a direction keeps it a unit vector, and it flips its dot product with any axis: dot(−x, y) = −dot(x, y).
2. On unit directions α(n) > 0. So the square root defining the charge can be squared away: e(n)² = 4π ε₀ ħ c α(n).
3. Put in the dipole law α(n) = α₀(1 + A n·d) together with α(−n) = α₀(1 − A n·d). The dipole terms cancel in the sum, which leaves e(n)² + e(−n)² = 2·(4π ε₀ ħ c)·α₀. This is the same for every n.
4. Take n = d. If e(d) = e(−d), squaring and using step 2 gives 4π ε₀ ħ c α₀ (1 + A) = 4π ε₀ ħ c α₀ (1 − A). This means 4π ε₀ ħ c α₀ A = 0. The prefactor is strictly positive, so A = 0, which contradicts A ≠ 0. So e(d) ≠ e(−d).

## Why the hypothesis is needed
In a world where α is the same in every direction, the second part fails: the charge is identical in every pair of opposite directions. So the result cannot hold in every world, and it is the nonzero dipole amplitude, the wild part of the claim, that makes it true.

The cancellation in step 3 also depends on α being exactly affine in cos θ, which is the dipole form. A positive α with a quadrupole term, for example, would break the constant antipodal sum.

```lean
/-- In some sky direction the inferred elementary charge differs from the charge
inferred in the opposite direction, yet the sum of the squared charges seen in
opposite directions is the same constant all over the sky. -/
def Result (w : World) : Prop :=
  (∃ C : ℝ, ∀ n, IsUnit3 n → w.charge n ^ 2 + w.charge (-n) ^ 2 = C) ∧
  (∃ n, IsUnit3 n ∧ w.charge n ≠ w.charge (-n))
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**Match.** The two numbered claims in the English do match `Result`: the antipodal sum of e² is constant on unit directions, and some n has e(n) ≠ e(−n). The English then claims more than `Result` does in two places:
- It says "the dipole only shows up in differences across the sky, never in antipodal sums." `Result` covers one specific sum, e(n)² + e(−n)². It says nothing about other antipodal combinations, such as e(n) + e(−n), which is not constant.
- It calls the answer "the elementary charge depends on direction" as if that were physics. In fact it comes from a modelling choice: `World.charge` is defined by holding c, ħ and ε₀ fixed and putting all of α's variation into e. Only the dimensionless α can be observed. Bekenstein's point is that blaming the variation on e, c or ħ is a matter of convention, not physics. So the headline interpretation goes beyond what is proved. Since I was told to answer NO when unsure, I answer NO.

**From the wild part.** No. The result relabels the hypothesis and adds no new consequence:
- The model defines e(n)² as k·α(n), with k = 4πε₀ħc > 0 by construction.
- The constant antipodal sum says only that the function x ↦ α₀(1 + A x) has an odd part that cancels when you set x and −x side by side. That is true of any affine function of n·d, so it is basic algebra about the dipole form. It does not depend on α actually varying in nature.
- The second part is just A ≠ 0, the hypothesis's own condition, carried through an injective map (multiply by k > 0, then take the square root).
- `notAlways` only shows that the second part fails when A = 0. That is the hypothesis restated, not new content that depends on it.

Nothing about Webb's claim does real work here. The same Lean would go through for any linear dipole field, for example the CMB temperature dipole, with "charge" renamed.

**Novelty.** Two things here are already well known:
- A pure dipole averages to its monopole over any antipodal pair. This is textbook spherical-harmonic parity (ℓ = 1 is odd).
- Reading a change in α as a change in e is Bekenstein's variable-charge framework (e = e₀ε(x), α̇/α = 2ε̇/ε). Barrow and O'Toole have used that framework to treat spatial variation.

I searched for "fine-structure constant spatial dipole variation interpreted as variation of electron charge e Bekenstein". Nothing in the results states this particular e² antipodal-sum identity, but that is only because it is too trivial to publish. That counts as known, not new.

**Verdict:** not worth keeping. It is a parity identity for a linear function, wrapped in a choice of units.

Sources:
- [Barrow & O'Toole, Spatial Variations of Fundamental Constants](https://arxiv.org/pdf/astro-ph/9904116)
- [Uzan, The fundamental constants and their variation](https://arxiv.org/pdf/hep-ph/0205340)
- [arXiv gr-qc/0208081 (Bekenstein-type variable-e theory)](https://arxiv.org/pdf/gr-qc/0208081)
- [arXiv astro-ph/0202129](https://arxiv.org/pdf/astro-ph/0202129)
- [Webb et al. 2010](https://arxiv.org/abs/1008.3907)
