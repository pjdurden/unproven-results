# An odd scale factor makes the Bang the only singularity and gives both branches positive cosmic time

- Hypothesis: #50 An anti-universe before the Big Bang ([file](../../hypotheses/050-an-anti-universe-before-the-big-bang.md), [Lean](../../formal/H050.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [050-an-odd-scale-factor-makes-the-bang-the-only-singularity-and-try2.lean](050-an-odd-scale-factor-makes-the-bang-the-only-singularity-and-try2.lean)

## Result
Assume the universe is a CPT-mirror pair. Then four things hold.
1. The scale factor vanishes only at the Bang: a(τ) = 0 exactly when τ = 0. No crunch or second singularity can occur on either side.
2. Before the Bang the scale factor is strictly negative. The orientation of space is reversed there.
3. Define cosmic (proper) time by t(τ) = ∫₀^τ a(σ) dσ. This is the time a comoving clock would read since the Bang. Then t is even: t(−τ) = t(τ). The map from conformal time to cosmic time is two-to-one, so cosmic time cannot serve as a single global clock across the Bang.
4. Wherever a is integrable, t(τ) > 0 for every τ ≠ 0. Comoving observers on the pre-Bang sheet also find the Bang a positive proper time in their past. On their side the conformal coordinate runs backward, yet their geometry still has the Bang behind them.

## How it follows from the hypothesis
1. Take τ < 0. Then −τ > 0, so a(−τ) > 0. Oddness gives a(τ) = −a(−τ), so a(τ) < 0.
2. For τ > 0 the World gives a(τ) > 0, and a(0) = 0 is given. With step 1 this shows the only zero of a is at τ = 0.
3. The change of variables x ↦ −x gives ∫₀^τ a(−x) dx = ∫_{−τ}^0 a. Oddness rewrites the left side as −∫₀^τ a. Flipping the integration limits gives t(−τ) = −∫_{−τ}^0 a = ∫₀^τ a = t(τ). This uses only linearity of the interval integral, so no integrability assumption is needed.
4. If τ > 0, then a > 0 on (0, τ), and an integral of a strictly positive integrable function is positive.
5. If τ < 0, write t(τ) = −∫_τ^0 a = ∫_τ^0 (−a). On (τ, 0), oddness gives −a(x) = a(−x), and a(−x) > 0 because −x > 0. So the integral is positive.

## Why the hypothesis is needed
Nothing in the World constrains a before the Bang. Take a(τ) = max(τ, 0). It meets every World axiom: it vanishes at the Bang and is positive after it. But it is also zero at τ = −1, so conclusion 1 fails. In the same model t(−1) = 0 while t(1) = 1/2, so cosmic time is no longer even and the pre-Bang side gets no positive proper time. The results come from the reflection through the Bang, meaning the odd scale factor, and not from the kinematic setup.

```lean
/-- cosmic (proper) time elapsed since the Bang, t(τ) = ∫₀^τ a(σ) dσ -/
def cosmicTime (w : World) (τ : ℝ) : ℝ :=
  intervalIntegral w.a 0 τ MeasureTheory.volume

def Result (w : World) : Prop :=
  (∀ τ : ℝ, w.a τ = 0 ↔ τ = 0) ∧
  (∀ τ : ℝ, τ < 0 → w.a τ < 0) ∧
  (∀ τ : ℝ, cosmicTime w (-τ) = cosmicTime w τ) ∧
  (∀ τ : ℝ, τ ≠ 0 → IntervalIntegrable w.a MeasureTheory.volume 0 τ → 0 < cosmicTime w τ)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
**MATCH.** The four Lean clauses do correspond to the four numbered English claims, and clause 4 correctly keeps the integrability condition. But the English says more than Result does:
- "The orientation of space is reversed there" is not in Result. Result only says a < 0 for τ < 0.
- "Cosmic time cannot serve as a single global clock" is not in Result. Result only says t is even.
- "Comoving observers on the pre-Bang sheet find the Bang a positive proper time in their past" is not in Result. Result only says ∫₀^τ a > 0 for τ < 0. Calling that a physical proper time, when a < 0 there, is a reading of the result, not something it proves. Since dt = a dτ, an observer moving forward in τ on that sheet sees t *decrease* toward the Bang. That weakens the "Bang behind them" story.
- "No crunch or second singularity can occur" is too strong. Result only says a has no other zero. A singularity can also come from a blowing up or from curvature blowing up, and Result says nothing about either.

**FROM_WILD.** The Result uses only the first clause of the Hypothesis, that a is odd, plus the World axioms a(0) = 0 and a > 0 for τ > 0. The density/antimatter clause and the entropy/arrow-of-time clause are never used, so the CPT and anti-universe content is decorative. Everything else is basic calculus:
- An odd function that is positive for τ > 0 is negative for τ < 0 and has only one zero.
- The integral of an odd function from 0 is even.
- A positive integrable function has a positive integral.

In effect the Result is "an odd function is odd," restated about integrals. The paper's actual dark-matter prediction (a right-handed neutrino of about 4.8×10⁸ GeV) is not touched. The "why the hypothesis is needed" counterexample (a = max(τ, 0)) only shows that oddness is an extra assumption, not that it does any deep work.

**NOVELTY.** Boyle, Finn and Turok state outright that the constraint forces a(−τ) = −a(τ), with a ∝ τ near the Bang. They also say the Bang is topologically enforced, which rules out bounces with a minimum scale factor above zero. Boyle and Turok's two-sheeted follow-up has a > 0 on one sheet and a < 0 on the other. Martin-Moruno and others discuss the sign flip of the scale factor and continuing in proper time versus conformal time.

**Verdict:** discard. It is a trivial corollary of an assumption the source paper already states, and the English overclaims physical meaning.

Searches: "Boyle Finn Turok CPT-symmetric universe scale factor odd a(-τ) = -a(τ) conformal time"

Sources:
- [CPT-symmetric universe, arXiv:1803.08930](https://arxiv.org/pdf/1803.08930v1)
- [Two-Sheeted Universe, Analyticity and the Arrow of Time, arXiv:2109.06204](https://arxiv.org/pdf/2109.06204)
- [CPT Symmetry in Projective de Sitter Universes, arXiv:2002.07550](https://arxiv.org/pdf/2002.07550)
- [Comment to the CPT-symmetric Universe, arXiv:1902.07584](https://arxiv.org/pdf/1902.07584)
