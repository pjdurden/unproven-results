# Continuous families of central configurations cannot change shape

- Hypothesis: #97 Finiteness of central configurations ([file](../../hypotheses/097-finiteness-of-central-configurations.md), [Lean](../../formal/H097.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [097-continuous-families-of-central-configurations-cannot-change-try2.lean](097-continuous-families-of-central-configurations-cannot-change-try2.lean)

## Result

Fix any number of bodies n and any positive masses. Let t ↦ γ(t) be a continuous one-parameter family of planar configurations in which every γ(t) is a central configuration. Then every ratio of mutual distances ‖γ(t)ᵢ − γ(t)ⱼ‖ / ‖γ(t)ₖ − γ(t)ₗ‖ is the same for all t. In other words, the bodies cannot move continuously through central configurations while their shape changes. Such a family can only rotate, reflect, translate and rescale a single shape. When the denominator has a repeated index (k = l), the ratio is 0 by convention, so it is constant for a trivial reason.

## How it follows from the hypothesis

1. **Similarity does not change the ratios.** Suppose yᵢ = a·R(xᵢ) + b, with a ≠ 0 and R a linear isometry. Then ‖yᵢ − yⱼ‖ = |a|·‖xᵢ − xⱼ‖. The factor |a| cancels in every ratio, so similar configurations have the same distance ratios.
2. **A fixed ratio takes only finitely many values.** The hypothesis gives a finite set S that contains a representative of every similarity class of central configurations. By step 1, the values a fixed ratio takes over all central configurations form a set V that lies inside the image of S. So V is finite.
3. **Each ratio changes continuously along the family.** Each body's position t ↦ γ(t)ᵢ is continuous. A central configuration is injective, so for k ≠ l the denominator ‖γ(t)ₖ − γ(t)ₗ‖ never vanishes. Therefore the ratio f(t) is continuous in t.
4. **The intermediate value theorem forces f to be constant.** Suppose f(s) ≠ f(t). Then f takes every value between f(s) and f(t), so that whole interval lies inside the finite set V. A nondegenerate real interval is infinite, which is a contradiction.

## Why the hypothesis is needed

The Result says that, for positive masses, central configurations contain no continuum of distinct shapes. That is exactly the open question. Roberts found a continuum of planar five-body central configurations when one mass is negative. For positive masses the statement is known only in special cases: for small n (n ≤ 4, through Euler, Lagrange and Hampton–Moeckel) and for generic masses when n = 5 (Albouy–Kaloshin).

Semialgebraic Sard does not settle it. That theorem gives only finitely many critical values of U²J. A curve of non-similar central configurations would stay at one energy level, so it would not contradict Sard. Ruling out such a curve is precisely what this Result asserts.

The Result is also close to the full conjecture in strength. Shub's theorem keeps normalized central configurations away from collisions. If there were infinitely many shapes, curve selection from semialgebraic geometry would then produce an arc of non-similar central configurations, and that arc would contradict the Result. This converse is not formalized here.

```lean
/-- Ratio of the mutual distance of bodies `i, j` to that of bodies `k, l`. -/
def distRatio {n : ℕ} (x : Fin n → Plane) (i j k l : Fin n) : ℝ :=
  ‖x i - x j‖ / ‖x k - x l‖

/-- Shape rigidity: along any continuous family of planar central configurations
(fixed positive masses), every ratio of mutual distances is constant. -/
def Result : Prop :=
  ∀ (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 < m i) →
    ∀ γ : ℝ → (Fin n → Plane), Continuous γ →
      (∀ t, IsCentralConfiguration m (γ t)) →
        ∀ (i j k l : Fin n) (s t : ℝ),
          distRatio (γ s) i j k l = distRatio (γ t) i j k l
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English statement says what `Result` says: along a continuous path of planar central configurations with fixed positive masses, every ratio of mutual distances stays constant. The k = l case comes out as 0 because Lean defines division by zero as 0, and the English notes this. Its extra remark ("can only rotate, reflect, translate, rescale") holds because equal distance ratios mean similar shapes in Euclidean space. The `IsCentralConfiguration` definition also checks out: λ can be any real, and the center of mass is well defined because the masses are positive. I see no loophole that makes the result hold for a trivial reason.
- **Why FROM_WILD is NO.** The proof is one step: a finite set of similarity classes, plus continuity and the intermediate value theorem, rules out a continuous path that changes shape. More importantly, the write-up itself admits that `Result` is basically equivalent to the hypothesis. Shub's lemma keeps normalized central configurations away from collisions. With that, semialgebraic curve selection turns infinitely many classes into a non-similar arc. So the converse holds by known mathematics. "There is no continuum of central configurations" is the standard way of saying the finiteness conjecture is true. It is not a new consequence of it. That makes `Result` a restatement of the open problem with a weaker but equivalent conclusion. The hypothesis carries all the weight, and the deduction adds nothing beyond "a finite set contains no interval." Not worth keeping.
- **Novelty: KNOWN.** In the literature, finiteness of central configurations and "no continuum" are the same question. Roberts' continuum with masses (1,1,1,1,−1/4) is the standard example of what finiteness rules out, and it needs a negative mass. Proven cases: n = 4 by Hampton–Moeckel, and generic masses for n = 5 by Albouy–Kaloshin. 2026 preprints also claim n = 5 for all positive masses (including one with a Lean-formalized proof) and partial results for n = 6. I could not confirm that those preprints are peer reviewed.
- **Searches:** one, on central configurations, finiteness, continuum, Smale's sixth problem and semialgebraic curves. It found no source that states the curve-selection equivalence explicitly. I'm relying on my own reasoning for that.

Sources:
- [Central configuration (Wikipedia)](https://en.wikipedia.org/wiki/Central_configuration)
- [Smale's 6th problem for generic masses (arXiv 2301.02305)](https://arxiv.org/abs/2301.02305)
- [Smale's sixth problem for five bodies, Lean-formalized (arXiv 2610.13100)](https://arxiv.org/pdf/2610.13100)
- [Finiteness for five bodies, all positive masses (arXiv 2610.16107)](https://arxiv.org/pdf/2610.16107)
- [Six bodies, Part I (arXiv 2610.23329)](https://arxiv.org/pdf/2610.23329)
- [Chang–Chen (arXiv 2303.02853)](https://web3.arxiv.org/pdf/2303.02853)
- [Yu–Zhu (arXiv 2103.08906)](https://pdf.arxiv.org/pdf/2103.08906)
