# A CPT-mirror Bang is the only zero of the scale factor, and no two-sided power law a ∝ |τ|^p can describe it

- Hypothesis: #50 An anti-universe before the Big Bang ([file](../../hypotheses/050-an-anti-universe-before-the-big-bang.md), [Lean](../../formal/H050.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [050-a-cpt-mirror-bang-is-the-only-zero-of-the-scale-factor-and-n-try2.lean](050-a-cpt-mirror-bang-is-the-only-zero-of-the-scale-factor-and-n-try2.lean)

## Result

Take any World that satisfies the CPT-mirror hypothesis. Two things follow.

1. **The Bang is the scale factor's only zero.** a(τ) = 0 exactly when τ = 0. There is no second Bang or crunch anywhere in the extended history. Before the Bang, a is strictly negative.
2. **No symmetric power law at the Bang.** Take any real exponent p and any constant c. If a(τ)/|τ|^p tends to c as τ → 0 from both sides (on the punctured neighbourhood), then c = 0.

In conformal time, a perfect fluid with equation of state w gives a ∝ τ^{2/(1+3w)} near a singularity. Part 2 therefore rules out every Bang where the scale factor follows the same power of |τ| on both sides. That includes the matter-like a ∝ τ², the kink a ∝ |τ|, and any other even, bounce-like profile, whatever the equation of state. The only behaviour a CPT mirror allows is one where the leading term carries the sign of τ, such as a ∝ τ under radiation domination. So a CPT-mirror Bang has to be a sign change that crosses zero, not a turnaround that touches zero.

## How it follows from the hypothesis

1. Put −τ into the first clause of the hypothesis. This gives a(τ) = −a(−τ) for every τ.
2. **Zero only at the Bang.** For τ > 0, `a_pos` gives a(τ) > 0. For τ < 0, step 1 together with `a_pos` at −τ > 0 gives a(τ) < 0. At τ = 0, `a_bang` gives a(0) = 0. So a(τ) = 0 if and only if τ = 0.
3. **The ratio is odd.** Let g(τ) = a(τ)/|τ|^p. Since |−τ| = |τ|, the first clause gives g(−τ) = −g(τ).
4. **Negation preserves the limit region.** The map τ ↦ −τ sends the punctured neighbourhood of 0 into itself: it is continuous at 0 and keeps τ ≠ 0. So if g → c there, then τ ↦ g(−τ) → c there as well.
5. By step 3, τ ↦ g(−τ) is the same function as −g. So −g → c, which means g → −c.
6. The punctured neighbourhood filter on ℝ is nontrivial, so limits are unique. Hence c = −c, and so c = 0.

## Why the hypothesis is needed

The bouncing World `wBounce` has a(τ) = |τ|. It meets every World axiom: a(0) = 0 and a > 0 after the Bang. For it, a(τ)/|τ|^1 equals 1 at every τ ≠ 0, so the ratio tends to 1, which is not 0. So Result fails without the hypothesis. The previously unused clause, oddness of the scale factor through the Bang, is exactly what excludes this case.

```lean
/-- A CPT-mirror Bang is the unique zero of the scale factor, and no two-sided power law
a(τ) ≈ c |τ|^p with c ≠ 0 can describe the scale factor at the Bang. -/
def Result (w : World) : Prop :=
  (∀ τ : ℝ, w.a τ = 0 ↔ τ = 0) ∧
  (∀ p c : ℝ,
    Filter.Tendsto (fun τ : ℝ => w.a τ / |τ| ^ p) (nhdsWithin (0 : ℝ) {0}ᶜ) (nhds c) → c = 0)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English claims more than Result says. (a) It says "Before the Bang, a is strictly negative." That is true as an intermediate step, but Result only states `a τ = 0 ↔ τ = 0`. (b) It says "no two-sided power law a ∝ |τ|^p can describe it." Result only rules out a nonzero limit of a/|τ|^p. It says nothing about a ∝ |τ|^p·sgn(τ) behaviour, which is fine, but it also says nothing about whether the limit exists at all. (c) "The only behaviour a CPT mirror allows is one where the leading term carries the sign of τ" is not proved anywhere. Result does not say that leading-order asymptotics exist or what form they take. (d) The paragraph about equations of state (a ∝ τ^{2/(1+3w)}) is interpretation added on top. Result does not formalise it.
- **FROM_WILD.** Result uses only the first clause of the hypothesis, `a(−τ) = −a(τ)`, together with the axioms `a_bang` and `a_pos`. The density/antimatter clause and the entropy clause, which are the actual "anti-universe" content, are never used. What remains is elementary real analysis: (1) an odd function that is positive on (0,∞) vanishes only at 0; (2) an odd function divided by the even function |τ|^p has a limit at the punctured 0 only if that limit is 0. Both are textbook facts about odd functions, and the hypothesis is used only as the bare statement "a is odd." Also, "no bounce" is close to a restatement of "a is odd." The `notAlways` witness wBounce is already the counterexample to the first clause, so the "why the hypothesis is needed" section just repeats it.
- **NOVELTY.** Boyle, Finn and Turok state this explicitly. Their Eq. (1) implies the scale factor is odd, a(−τ) = −a(τ), with a ∝ τ near the bang. They argue the bang is a topologically enforced singularity, which excludes nonsingular bounces. That is the physical content of Result, so Result adds nothing new. The Boyle–Turok two-sheeted paper also describes a < 0 on the other sheet, which matches the "strictly negative before the Bang" step.
- Search used: "Boyle Finn Turok CPT-symmetric universe scale factor odd a(-τ) = -a(τ) radiation conformal time".
- **Verdict:** discard. The math is trivial, the result restates the modelling assumption, and it is already in the source paper.

Sources:
- [Boyle, Finn, Turok – CPT-Symmetric Universe (arXiv:1803.08930)](https://arxiv.org/pdf/1803.08930v1)
- [Boyle, Turok – Two-Sheeted Universe, Analyticity and the Arrow of Time (arXiv:2109.06204)](https://arxiv.org/pdf/2109.06204)
- [Comment to the CPT-symmetric Universe (arXiv:1902.07584)](https://arxiv.org/pdf/1902.07584)
- [CPT Symmetry in Projective de Sitter Universes (arXiv:2002.07550)](https://arxiv.org/pdf/2002.07550)
