# Central configurations cannot be deformed continuously except by similarity

- Hypothesis: #97 Finiteness of central configurations ([file](../../hypotheses/097-finiteness-of-central-configurations.md), [Lean](../../formal/H097.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [097-central-configurations-cannot-be-deformed-continuously-excep-try2.lean](097-central-configurations-cannot-be-deformed-continuously-excep-try2.lean)

## Result
Fix n and positive masses m₁, …, mₙ. Let γ(t), for t in ℝ, be a continuous path of planar configurations in which every γ(t) is a central configuration for these masses. Then the ratios of mutual distances stay the same along the whole path. For all bodies i, j, k, l and all times s, t:

r_ij(t) · r_kl(s) = r_ij(s) · r_kl(t), where r_ij(t) = ‖γ(t)_i − γ(t)_j‖.

So central configurations are rigid. A continuous motion through central configurations can only scale, rotate or translate the shape. It cannot change the shape.

## How it follows from the hypothesis
1. **Similarity keeps normalized distances.** Define the normalized distance d_ij(x) = ‖x_i − x_j‖ / Σ_{k,l} ‖x_k − x_l‖. Suppose y_i = a·R(x_i) + b, with a ≠ 0 and R a linear isometry. Then every mutual distance is multiplied by |a|. This factor cancels in d_ij, so similar configurations have the same normalized distances.
2. **Each d_ij takes finitely many values on central configurations.** The Hypothesis gives a finite set S such that every central configuration is similar to some member of S. By step 1, the value of d_ij at any central configuration lies in the finite set {d_ij(y) : y ∈ S}.
3. **The trivial case.** If Fin n has no two distinct elements, then i = j and k = l, and both sides of the identity are 0.
4. **The denominator stays positive.** Otherwise pick two bodies a ≠ b. Each γ(t) is injective, so ‖γ(t)_a − γ(t)_b‖ > 0. This one term is bounded by the double sum, so Σ_{k,l} ‖γ(t)_k − γ(t)_l‖ > 0 for every t.
5. **Continuity.** The function t ↦ d_ij(γ(t)) is a continuous function divided by a continuous function that is never zero. So it is continuous from ℝ to ℝ.
6. **A continuous real function with finitely many values is constant.** Suppose g(s) < g(t). By the intermediate value theorem, every point of [g(s), g(t)] is a value of g. That interval is infinite, but the values of g all lie in a finite set, which is a contradiction. The case g(s) > g(t) is symmetric. So d_ij(γ(t)) = d_ij(γ(s)) for all i, j, s, t.
7. **Clear the denominators.** Write D(t) for the sum of all mutual distances at time t. Steps 4 and 6 give r_ij(t)·D(s) = r_ij(s)·D(t) and r_kl(t)·D(s) = r_kl(s)·D(t). After multiplying by D(s) > 0, the target identity is a linear combination of these two equations.

## Why the hypothesis is needed
To prove the Result, you must rule out every continuous one-parameter family of central configurations with positive masses that really changes shape. For general n, nobody knows how to do that. Finiteness up to similarity has been proved only in small cases. For larger n, even the absence of such continuous families is open. Continuous families do exist once one mass is allowed to be negative, so positivity has to play an essential role. In the proof, the Hypothesis is the only source of the finite set of values in step 2. Without it, step 6 has nothing to work with, because d_ij could sweep out a whole interval.

```lean
/-- Rigidity of central configurations: along any continuous path of central
configurations with fixed positive masses, all ratios of mutual distances are constant,
i.e. `r_ij(t) * r_kl(s) = r_ij(s) * r_kl(t)`. -/
def Result : Prop :=
  ∀ (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 < m i) →
    ∀ γ : ℝ → (Fin n → Plane), Continuous γ →
      (∀ t, IsCentralConfiguration m (γ t)) →
        ∀ (s t : ℝ) (i j k l : Fin n),
          ‖γ t i - γ t j‖ * ‖γ s k - γ s l‖ = ‖γ s i - γ s j‖ * ‖γ t k - γ t l‖
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English matches the Lean. The Lean says that along any continuous ℝ-indexed path of planar central configurations with fixed positive masses, every cross-ratio of distances r_ij(t)·r_kl(s) = r_ij(s)·r_kl(t) holds. In the plane that is the same as "the shape changes only by similarity", which is what the English says. The English adds nothing beyond that.
- **From the wild part.** No, in the sense the rubric means. The Result is a strictly weaker corollary of the Hypothesis: if there are finitely many shapes, there can be no continuum of shapes. The proof just pulls a finite set of values out of the Hypothesis and applies the intermediate value theorem (continuous plus finitely many values means constant). That uses the Hypothesis only to get "finitely many values", which is exactly the decorative or special-case use the rubric excludes.
  - The Result is a weakened restatement of the open problem. It is still open, and it would follow from Smale 6. But the derivation has no content beyond the folklore remark that finiteness rules out continua.
  - Nothing new is learned. The step "a continuous function with finitely many values is constant" is trivial.
  - Positive masses appear only because they are passed through to the Hypothesis.
- **Novelty.** The "finiteness excludes continua" framing is standard in this literature. Roberts' continuum for masses (1,1,1,1,−1/4) is the usual example of what positivity has to rule out, and finiteness results are described as excluding such continua. The Result is that well-known implication. I found no source that states it as a separate theorem, but it is folklore and not a new result.
- **Side flag.** A Zenodo page attributed to T. Nagy (2026) claims finiteness for all N, but it is unrefereed and conflicts with the open status. There is also a 2026 preprint (arXiv 2610.13100) on the five-body case with a proof formalized in Lean. Neither changes the verdict.
- **Verdict:** not worth keeping. It is a trivial weakening of the hypothesis.
- **Searches:** "finiteness central configurations implies no continuum of central configurations Smale sixth problem".

Sources:
- [Wikipedia: Central configuration](https://en.wikipedia.org/wiki/Central_configuration)
- [Smale's 6th problem for generic masses (arXiv 2301.02305)](https://arxiv.org/html/2301.02305v2)
- [Smale's sixth problem for five bodies in the plane, Lean-formalized (arXiv 2610.13100)](https://arxiv.org/pdf/2610.13100)
- [Finiteness for five bodies, all positive masses (arXiv 2610.16107)](https://arxiv.org/pdf/2610.16107)
- [Zenodo, Nagy claim (unverified)](https://zenodo.org/records/19203285/files/smale6_visualization.html)
- [arXiv 2103.08906](https://pdf.arxiv.org/pdf/2103.08906)
- [Planar N-body CCs with homogeneous potential (arXiv 1810.13011)](https://arxiv.org/pdf/1810.13011)
