# A decaying Higgs vacuum requires a nonconvex Higgs potential, even along any decay path

- Hypothesis: #52 The vacuum is false and will decay ([file](../../hypotheses/052-the-vacuum-is-false-and-will-decay.md), [Lean](../../formal/H052.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [052-a-decaying-higgs-vacuum-requires-a-nonconvex-higgs-potential-try3.lean](052-a-decaying-higgs-vacuum-requires-a-nonconvex-higgs-potential-try3.lean)

## Result
Suppose the electroweak vacuum is metastable in the sense of the hypothesis. Then the effective Higgs potential V is not a convex function of the field. The stronger, local form also holds: take our vacuum v and any field value ψ with lower energy, V(ψ) < V(v). On the whole field interval between v and ψ, V is not convex.

Why this matters physically: the exact 1PI effective potential is a Legendre transform, so it is convex automatically. A convex potential has no false vacua, because any local minimum of a convex function is a global one. So if the hypothesis is true, the decaying vacuum cannot be read off the exact convex effective potential. It has to live in the nonconvex, RG-improved perturbative potential. On every path to a lower state, that potential also cannot be convex.

## How it follows from the hypothesis
1. From the hypothesis, take a field value φ with V(φ) < V(v). This is the metastability clause, the part of the claim that makes it surprising. Together with that, use the modelling assumption that v is a local minimum.
2. Key lemma: let v be a local minimum and ψ any point with V(ψ) < V(v). Then V is not convex on the interval uIcc v ψ. Proof: look at the points x_t = v + t(ψ - v). As t → 0⁺, x_t → v. So for all small enough t > 0 we have V(v) ≤ V(x_t), and we may also take t < 1. Pick one such t; this works because the filter of right-neighbourhoods of 0 is nontrivial.
3. If V were convex on the interval, then since x_t = (1-t)v + tψ, we would get V(x_t) ≤ (1-t)V(v) + tV(ψ). Combined with step 2 this gives t(V(v) - V(ψ)) ≤ 0. But t > 0 and V(ψ) < V(v), so this is a contradiction.
4. Global nonconvexity: if V were convex on all of ℝ, it would be convex on the subinterval between v and φ, because that interval is convex. This contradicts step 3 applied to the φ from step 1.

## Why the hypothesis is needed
Take a world with a constant potential V ≡ 0, vacuum v = 1, Γ = 0, and a subluminal wall profile. It satisfies every axiom of `World`: a constant function has a local minimum everywhere, and it is a global minimum, so Γ = 0 is consistent. But V is convex, so Result fails. Being a local minimum is not enough to force nonconvexity. The force comes from the wild clause that a lower-energy state exists.

```lean
/-- Metastability forces nonconvexity: the potential is not convex on the whole
field line, and it is not convex on the field interval joining our vacuum to any
lower-energy state. -/
def Result (w : World) : Prop :=
  ¬ ConvexOn ℝ Set.univ w.V ∧
  ∀ ψ : ℝ, w.V ψ < w.V w.v → ¬ ConvexOn ℝ (Set.uIcc w.v ψ) w.V
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English matches Result. It says V is not convex on ℝ, and not convex on uIcc v ψ for every ψ with V(ψ) < V(v). In this model the field is a single real number, so the only "decay path" is that interval. The real Higgs is a complex doublet, so "any decay path" would be an overreach there, but it is not one here. The paragraph on the 1PI effective potential being convex is commentary and is not formalised. It is accurate commentary.
- **FROM_WILD: NO.** The proof uses one fact: a local minimum of a convex function is a global minimum. That is textbook convex analysis. The only parts of the hypothesis it touches are two:
  - the modelling field `v_localMin`;
  - the clause ∃φ, V φ < V v. That clause just says v is not a global minimum, which is the definition of "false vacuum". It is not the surprising content of the claim.

  The parts that carry the physics are never used: Γ > 0, the wall speed tending to 1, and τ ≈ 10^139 yr. So Result is the contrapositive of "convex ⇒ local min is global", applied to the definition of metastability. The "Why the hypothesis is needed" section only shows that the definitional clause is necessary. It does not show the wild physics is. The lifetime clause, which was the thing worth testing, has no effect on the result.
- **NOVELTY: KNOWN.** That the exact effective potential is convex (it is a Legendre transform) while perturbative or false-vacuum potentials are not is the well-known "convexity problem". The literature also already says that decay rates come from a non-convex false-vacuum effective action. One standard-mode search: "effective potential convexity false vacuum metastability perturbative nonconvex Legendre transform".
  - Plascencia & Tamarit, [arXiv:1510.07613](https://arxiv.org/pdf/1510.07613) and [arXiv:1611.07557](https://www.arxiv.org/pdf/1611.07557): decay rates are set by a non-convex false-vacuum effective action.
  - Convex Higgs effective potential, [arXiv:1603.01540](https://arxiv.org/pdf/1603.01540).
  - Devoto et al., false-vacuum decay review, [arXiv:2205.03140](https://arxiv.org/pdf/2205.03140).
  - Cosmic phase transitions review, [arXiv:1811.01948](https://arxiv.org/pdf/1811.01948): the convexity problem.
  - Finite-volume convexity, [arXiv:1507.02498](https://arxiv.org/pdf/1507.02498).
- **Verdict: don't keep it.** It is a definitional, textbook fact that the formal setup dresses up as a consequence of the hypothesis.

Sources:
- https://arxiv.org/pdf/1510.07613
- https://www.arxiv.org/pdf/1611.07557
- https://arxiv.org/pdf/1603.01540
- https://arxiv.org/pdf/2205.03140
- https://arxiv.org/pdf/1811.01948
- https://arxiv.org/pdf/1507.02498
