# A dipole in α makes the elementary charge differ between opposite sky directions while the antipodal sum of e² stays the same everywhere

- Hypothesis: #31 Constants of nature vary across space ([file](../../hypotheses/031-constants-of-nature-vary-across-space.md), [Lean](../../formal/H031.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [031-a-dipole-in-makes-the-elementary-charge-differ-between-oppos-try1.lean](031-a-dipole-in-makes-the-elementary-charge-differ-between-oppos-try1.lean)

## Result
Assume α varies across the sky as a dipole. Write e(n) = √(4π ε₀ ħ c α(n)) for the elementary charge inferred along a line of sight n. Then there is a sky direction d with these two properties:

1. **The charge is different at opposite ends of the sky:** e(d) ≠ e(−d).
2. **The antipodal sum of e² is the same in every direction:** for every unit direction n, e(n)² + e(−n)² = e(d)² + e(−d)².

So the charge seen in a given direction changes over the sky. The sum e(n)² + e(−n)² over a pair of opposite directions does not change. An observer who averages e² over any pair of opposite absorbers gets the same number wherever they look.

## How it follows from the hypothesis
1. Flipping a unit vector gives another unit vector. Also, dot(−n, d) = −dot(n, d). (`unit3_neg`, `dot_neg_left`, `dot_neg_neg`)
2. On unit directions, e(n)² = K·α(n), where K = 4π ε₀ ħ c > 0. This holds because the square root is taken of a positive number. (`charge_sq`)
3. The hypothesis gives α₀ > 0, A ≠ 0 and a unit axis d with α(n) = α₀(1 + A·n·d). Taking the axis itself, d·d = 1 and (−d)·d = −1.
4. Suppose e(d) = e(−d). Squaring both sides and using step 2 gives K·α₀(1 + A) = K·α₀(1 − A). So K·(α₀·A) = 0. Since K > 0 and α₀ > 0, this forces A = 0, which contradicts A ≠ 0. So e(d) ≠ e(−d).
5. For any unit n, use steps 1 and 2: e(n)² + e(−n)² = K·α₀(1 + A·x) + K·α₀(1 − A·x) = 2Kα₀, where x = n·d. The same calculation for n = d gives the same value 2Kα₀.

## Why the hypothesis is needed
Take the world where α is the same constant 1/137 in every direction. Then e(d) and e(−d) are literally the same expression, so no direction d satisfies property 1, and the Result fails there (`needs`). The difference between opposite directions comes only from the nonzero dipole amplitude A. The fixed antipodal sum comes from the dipole being linear in cos θ.

```lean
/-- Result: some sky direction d sees a different elementary charge from its antipode,
while the antipodal sum of squared charges is the same for every direction. -/
def Result (w : World) : Prop :=
  ∃ d : Fin 3 → ℝ, IsUnit3 d ∧ w.charge d ≠ w.charge (-d) ∧
    ∀ n : Fin 3 → ℝ, IsUnit3 n →
      w.charge n ^ 2 + w.charge (-n) ^ 2 = w.charge d ^ 2 + w.charge (-d) ^ 2
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**MATCH.** The English claim says what `Result` says and no more. It claims there is a direction d with e(d) ≠ e(−d), and that e(n)² + e(−n)² is the same for every unit n. That is exactly the Lean statement. The line "an observer who averages e² over opposite absorbers gets the same number" just restates the second property. One small issue: the write-up talks about "the elementary charge" varying, but the model only defines `charge` as √(4π ε₀ ħ c α(n)), with ε₀, ħ and c held fixed by construction. That choice belongs to the model and is not something derived, but `Result` doesn't claim more than this, so MATCH holds.

**FROM_WILD.** The answer is NO. The hypothesis is used, but only to supply a functional form. Everything else is a one-line algebraic fact about functions that are affine in n·d:
- f(n) = α₀(1 + A n·d) gives f(n) + f(−n) = 2α₀. This is the definition of a pure dipole: the antipodal average gives back the monopole.
- f(d) − f(−d) = 2α₀A ≠ 0. This just restates A ≠ 0.
- e² = Kα with K > 0 rescales both facts. It is a definition (a modelling assumption), not physics.

Nothing here depends on whether α actually varies in the real universe. The same statement holds for any quantity with a pure dipole profile, such as the CMB kinematic dipole or a temperature map. That makes the result a restatement or special case of the hypothesis's own parameterisation.

There is also a fragility. The "constant antipodal sum" comes only from dropping higher multipoles and any redshift dependence. Real fits add a monopole offset and sometimes a z-dependence, and the latter (dipole × r(z)) breaks the antipodal relation once the two absorbers sit at different distances. So the result is not a robust physical prediction, and it can't tell "e varies" apart from "ε₀, ħ or c varies". It adds no physical content.

**NOVELTY.** That a dipole term cancels in antipodal averages, leaving the monopole, is textbook multipole analysis. The varying-α literature writes the model as Δα/α = A cos Ψ (+ monopole) and fits it in exactly these terms (King, Webb et al. 2012; Martins review; Pinho & Martins 2016). Rewriting it in terms of e² = 4π ε₀ ħ c α is a relabelling. My search found no source that states "the antipodal sum of e² is constant" as its own result. But it is an immediate corollary of the standard parameterisation, so I count it as KNOWN.

**Verdict:** Not worth keeping. It is trivial algebra on the assumed dipole form, and the "wild" physics does no work in it.

Sources:
- [King, Webb et al. 2012, arXiv:1202.4758](https://arxiv.org/abs/1202.4758)
- [Pinho & Martins 2016, arXiv:1603.04498](https://arxiv.org/abs/1603.04498v1)
- [Martins, varying constants review, arXiv:1709.02923](https://arxiv.org/pdf/1709.02923)
- [Clusters + Planck dipole/monopole constraints, arXiv:1605.03053](https://arxiv.org/pdf/1605.03053)
- [Challenges for ΛCDM update, arXiv:2105.05208](https://arxiv.org/pdf/2105.05208)
- [Webb et al. 2010, arXiv:1008.3907](https://arxiv.org/abs/1008.3907)
