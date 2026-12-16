# Continuous motions through central configurations with masses from a countable set never change shape

- Hypothesis: #97 Finiteness of central configurations ([file](../../hypotheses/097-finiteness-of-central-configurations.md), [Lean](../../formal/H097.lean))
- Date: 2026-12-16
- Status: REJECTED
- Lean: [097-continuous-motions-through-central-configurations-with-masse-try1.lean](097-continuous-motions-through-central-configurations-with-masse-try1.lean)

## Result

Fix any countable set C of positive reals, for example all positive rationals. Let n points move continuously in the plane. Suppose that at each instant t the points form a central configuration for some choice of masses from C. The masses may depend on t in any way, including jumping wildly from one instant to the next.

Then the motion never changes shape. Between any two instants s and t, all mutual distances are multiplied by one common positive factor.

So rational-mass central configurations cannot be continuously deformed into one another, except by motions that keep the shape fixed. This holds even when the masses may be re-chosen at every moment.

## How it follows from the hypothesis

1. For four indices i, j, k, l, consider the distance ratio |x_i - x_j| / |x_k - x_l|. A similarity multiplies every distance by the same |a| ≠ 0, so this ratio is a similarity invariant (`distRatio_eq`).
2. For one fixed positive mass vector, the hypothesis gives finitely many similarity classes of central configurations. Hence the ratio takes only finitely many values on them (`ratios_finite`).
3. There are only countably many mass vectors with entries in C. Taking the union over all of them, the ratio takes only countably many values on all central configurations with masses in C (`ratios_countable`).
4. Bodies in a central configuration are at distinct points, so for k ≠ l the ratio is a continuous function of time along the motion. By step 3 its range is countable.
5. The range of a continuous function on the line contains the whole interval between any two of its values. A countable set has Lebesgue measure zero, so that interval has length zero and the function is constant (`const_of_countable_range`).
6. Fix one pair k ≠ l. Constancy of all ratios against this pair says that every distance scales by the factor |x_k(t) - x_l(t)| / |x_k(s) - x_l(s)|, which is positive. If no such pair exists there is at most one body and the claim is trivial.

## Why the hypothesis is needed

The finiteness claim enters only at step 2, and everything else is soft. Without it, some positive mass vector might admit a continuous curve of pairwise non-similar central configurations. Taking C to be the finite set of those masses, that curve would violate the Result. A proof of the Result without the hypothesis would therefore have to rule out such continua for every n and all positive masses, which is the essential difficulty of Smale's problem.

The Result is also not a rephrasing of the hypothesis. The hypothesis concerns one mass vector at a time and says nothing about motions. The Result concerns motions along which the masses may change at every instant among infinitely many possibilities, where the set of available shapes can be infinite. Finiteness is lost in that setting, and the conclusion comes from combining countability with connectedness.

```lean
/-- Let `C` be a countable set of positive reals. If `n` points move continuously in the
plane and at every instant form a central configuration for some masses taken from `C`
(the masses may depend on the instant in an arbitrary way), then between any two instants
all mutual distances are multiplied by one common positive factor. -/
def Result : Prop :=
  ∀ C : Set ℝ, C.Countable → (∀ c ∈ C, 0 < c) →
    ∀ (n : ℕ) (x : ℝ → Fin n → Plane), Continuous x →
      (∀ t : ℝ, ∃ m : Fin n → ℝ, (∀ i, m i ∈ C) ∧ IsCentralConfiguration m (x t)) →
        ∀ s t : ℝ, ∃ c : ℝ, 0 < c ∧
          ∀ i j : Fin n, ‖x t i - x t j‖ = c * ‖x s i - x s j‖
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND

NOTES:

**1. Match.**
- The headline and the "Result" section say what the Lean says: C is countable and positive, the masses may depend on t arbitrarily, x is continuous on ℝ, and there is one common positive factor between any two instants.
- "Never changes shape" is fair, because proportional mutual distances in the plane mean the configurations are similar (reflections allowed).
- The claim that the Result is "not a rephrasing of the hypothesis" is commentary, not part of the Lean statement. It is misleading, for the reasons below.

**2. From wild.** The hypothesis is needed: I know of no unconditional proof for all n. It still fails the "restatement or special case" test, because the Result is equivalent to the hypothesis up to standard soft facts.

- **Result ⇒ Hypothesis.**
  - Fix positive masses m and take C = {m_1, …, m_n}, a finite set. The central configurations for m, normalized to center of mass 0 and moment of inertia 1, form a semialgebraic set. That set has finitely many connected components, each path-connected.
  - If there were infinitely many similarity classes, some component would contain two non-similar configurations. A continuous path joining them, extended to ℝ by constants, would violate the Result.
  - So the Result for finite C already gives finiteness for every mass vector.
- **Hypothesis ⇒ Result.** For fixed m, finitely many classes means the distance ratios take finitely many values. The countable C adds only "a countable union of finite sets is countable, and a continuous real function with countable range is constant". This step is routine and uses no celestial mechanics.
- **What remains.** The core is "there is no continuum of non-similar central configurations for fixed positive masses", the usual way of viewing Smale's sixth problem. The submission half-concedes this when it says a curve of non-similar configurations would violate the Result with C finite. The time-varying masses look like a strengthening but add no real content.
- **No physical content.** The path x(t) is any continuous curve and need not solve Newton's equations. The title's "motions" therefore suggests more dynamics than is there.

**3. Novelty.** I ran three web searches and judged from result summaries, without reading the papers in full. They covered finiteness versus continua of central configurations, continuous families with countable or rational masses, and motions that stay central configurations (Saari / homographic). I did not find the countable-mass-set statement. The nearby material is known:
- Finiteness for generic masses: https://arxiv.org/pdf/2301.02305
- Recent preprints on five bodies with all positive masses. If correct, they make the planar n = 5 case unconditional:
  - https://arxiv.org/pdf/2610.13100 (with a Lean formalization)
  - https://arxiv.org/pdf/2610.16107
  - https://arxiv.org/pdf/2610.28168
- Six bodies, partial result: https://arxiv.org/pdf/2610.23329
- The search summaries also cite Roberts' continuum for masses (1, 1, 1, 1, −1/4), which is the fixed-mass "continuum" version of the question. It involves a negative mass, so it does not contradict the Result.
- For actual Newtonian solutions, a related statement about motions that remain central configurations at all times is in Xiang–Zhang: https://arxiv.org/pdf/1306.1047
- Background: https://en.wikipedia.org/wiki/Central_configuration

"NOT FOUND" applies only to the exact countable-mass wording. It is not evidence of real novelty, since the extension is a short exercise.

**Verdict:** not worth keeping. It is Smale's sixth problem restated as "no continuous deformation", plus a routine countability argument.
