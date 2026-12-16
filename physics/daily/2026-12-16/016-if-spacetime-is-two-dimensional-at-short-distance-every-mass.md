# If spacetime is two-dimensional at short distance, every massless loop of critical dimension d between 2 and 4 is finite and, when P' is continuous, sees an average spectral dimension of exactly d

- Hypothesis: #16 Spacetime becomes two-dimensional at short distance ([file](../../hypotheses/016-spacetime-becomes-two-dimensional-at-short-distance.md), [Lean](../../formal/H016.lean))
- Date: 2026-12-16
- Status: PROVED IN LEAN from the hypothesis (no extra axioms); Lean also proves a world where the result fails, so the modelling assumptions alone do not give it; not reviewed by a human
- Lean: [016-if-spacetime-is-two-dimensional-at-short-distance-every-mass.lean](016-if-spacetime-is-two-dimensional-at-short-distance-every-mass.lean)

## Result

Take a massless one-loop integral at zero external momentum, with total propagator power s = d/2. In proper-time form it is, up to the constant 1/Γ(s),

∫₀^∞ σ^(d/2 - 1) P(σ) dσ.

The number d = 2s is the critical dimension of the loop, meaning the flat dimension in which it diverges logarithmically. In flat space of any fixed dimension this integral has no scale, and it diverges for every d. In a world satisfying the hypothesis, the following hold.

1. **Finite window.** For every real d with 2 < d < 4, the integral converges with no cutoff and no mass, and it is strictly positive. The loop therefore defines a genuine probability distribution over diffusion scales σ.
2. **Exact sum rule.** If P' is continuous, the spectral dimension averaged over that distribution is exactly d:

   ⟨d_S⟩ = ∫ σ^(d/2 - 1) P d_S dσ / ∫ σ^(d/2 - 1) P dσ = d.

   The shape of the crossover, the scale where it happens and any intermediate wiggles all drop out. For example, the loop with s = 3/2 always sees average dimension 3.
3. **Sharp lower edge.** For every d < 2 the integral diverges, so the window cannot extend below 2.

Each massless loop in the window sees, on average, exactly its own critical dimension.

The continuity of P' is used only in part 2, where it makes the averaged integrand integrable at intermediate scales. The edge case d = 2 is not decided.

## How it follows from the hypothesis

1. **Scaling identity** (`scale_deriv`). For every real q, the derivative of σ^q P(σ) is σ^(q-1) P(σ) (q - d_S(σ)/2). So σ^q P increases where d_S ≤ 2q and decreases where d_S ≥ 2q (`scale_le`, `scale_ge`).
2. **Short distance** (`uv_all`). Since d_S → 2, we have d_S < (2+d)/2 below some scale δ. Step 1 with q = (2+d)/4 gives P ≤ C σ^(-q) there, with q < d/2. This uses the wild claim.
3. **Long distance** (`ir_all`). Since d_S → 4, we have d_S > (4+d)/2 above some scale R. Step 1 with q = (4+d)/4 gives P ≤ K σ^(-q) there, with q > d/2.
4. **Finiteness** (`int_of_bounds`, `weight_int`). These bounds make σ^(d/2-1) P integrable at both ends, and continuity handles the middle. Positivity of P makes the integral positive (`weight_integral_pos`).
5. **Vanishing boundary terms** (`bdry_zero`, `bdry_top`). The same bounds show that σ^(d/2) P tends to 0 both as σ → 0 and as σ → ∞.
6. **Sum rule** (`sum_rule`). Near both ends d_S lies between 0 and 5, so the weight times d_S is also integrable. Integrating the identity of step 1 with q = d/2 over all scales gives 0 = (d/2) ∫ weight - (1/2) ∫ weight · d_S. Dividing by the positive integral gives ⟨d_S⟩ = d.
7. **Divergence below 2** (`weight_not_int`). If d < 2, then d_S > d near σ = 0, so σ^(d/2) P decreases there. The weight is then at least c/σ with c > 0, which is not integrable.

## Why the hypothesis is needed

The world P(σ) = 1/σ², which is four-dimensional at every scale, satisfies every assumption in `World`. At d = 3 its weight is σ^(1/2)/σ², which is at least 1/σ for σ ≤ 1, so the integral diverges and there is no distribution to average over. The theorem `needs` proves this.

The long-distance assumption supplies only the upper edge of the window. The lower edge, and hence the existence of the window, comes from the short-distance limit. Parts 1 and 3 test the value 2 from both sides: a short-distance limit above 2 would break part 1 for d just above 2, and a limit below 2 would break part 3 for d just below 2.

```lean
/-- Proper-time integrand of a massless one-loop integral at zero external momentum with
total propagator power `d / 2` (the constant `1/Γ(d/2)` is dropped). Its critical
dimension, where it diverges logarithmically in flat space, is `d`. -/
def loopWeight (w : World) (d : ℝ) (σ : ℝ) : ℝ := σ ^ (d / 2 - 1) * w.P σ

/-- For every `d` strictly between 2 and 4 the massless loop of critical dimension `d` is
finite and positive, and (when `P'` is continuous) the spectral dimension averaged over
scales with the loop integrand as weight is exactly `d`.
For every `d < 2` the massless loop diverges. -/
def Result (w : World) : Prop :=
  (∀ d : ℝ, 2 < d → d < 4 →
    MeasureTheory.IntegrableOn (loopWeight w d) (Set.Ioi 0) ∧
    (0 < (∫ σ in Set.Ioi (0:ℝ), loopWeight w d σ)) ∧
    (ContinuousOn w.P' (Set.Ioi 0) →
      MeasureTheory.IntegrableOn (fun σ : ℝ => loopWeight w d σ * specDim w σ) (Set.Ioi 0) ∧
      (∫ σ in Set.Ioi (0:ℝ), loopWeight w d σ * specDim w σ) /
        (∫ σ in Set.Ioi (0:ℝ), loopWeight w d σ) = d)) ∧
  (∀ d : ℝ, d < 2 → ¬ MeasureTheory.IntegrableOn (loopWeight w d) (Set.Ioi 0))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: NOT FOUND
NOTES:

**MATCH**
- The numbered claims correspond clause by clause to `Result`:
  - integrability and strict positivity for 2 < d < 4
  - the weighted average equal to d, with continuity of P' assumed only there
  - non-integrability for d < 2
- The text states that d = 2 is undecided, that 1/Γ(d/2) is dropped, and that this is a one-loop integral at zero external momentum.
- The headline is looser than the body. "Every massless loop" should read "every massless one-loop integral at zero external momentum". Loops with external momentum or several propagator times are not functionals of P(σ) alone.
- The remarks about flat space, and about what breaks if the short-distance limit is not 2, are correct commentary but are not part of `Result`.
- For d ≤ 0 the "loop" reading has no physical meaning, though the divergence statement still holds.

**FROM_WILD**
- `Result` does not follow from the `World` assumptions. P = 1/σ² satisfies all of them, and its d = 3 integral diverges at small σ.
- The limit is used quantitatively from both sides. d_S close to 2 from above gives convergence for every d > 2, and d_S close to 2 from below gives divergence for every d < 2.
- If d_S has any short-distance limit other than 2, `Result` fails. A limit above 2 breaks part 1 and a limit below 2 breaks part 3.
- It is not a literal restatement. The hypothesis is a pointwise limit of a logarithmic derivative, while `Result` concerns global integrals.

Objections that weaken this YES without overturning it:
- The sum rule is not specific to two dimensions. For any short-distance dimension D < 4, the same proof gives average = d on the window (D, 4). The wild claim fixes only the lower edge and guarantees that the averages exist for all d in (2, 4).
- The window is ordinary power counting: P scales roughly as 1/σ at short distance and 1/σ² at long distance. If the short-distance limit is assumed to exist, parts 1 and 3 amount to saying that it equals 2.
- "Exactly its own critical dimension" sounds deeper than it is. The weight σ^(d/2-1) already contains d, and the identity is one integration by parts with vanishing boundary terms.

**NOVELTY**
I found no source stating the averaged spectral dimension identity ⟨d_S⟩ = d, or the (2, 4) window in this form. The ingredients are standard, so this is a short corollary, not a new mechanism:
- **Window:** this is the fundamental strip of the Mellin transform of P, set by its small-σ and large-σ exponents.
- **Sum rule:** this is the Mellin rule M[σP'](s) = -s M[P](s) with s = d/2, divided by M[P](s). A specialist would derive it in a few lines.
- **Physics idea:** the link between a short-distance spectral dimension near 2 and better ultraviolet behaviour is already in the literature.

Searches covered:
- scale-averaged spectral dimension and sum rules
- the heat-kernel Mellin transform and its convergence strip
- the spectral zeta function and logarithmic derivative
- massless loop or tadpole finiteness under dimensional reduction
- power counting with spectral dimension 2
- Mellin fundamental strip and derivative rules

Limits of the search: I read only the abstract of Carlip's review. The full PDFs of 1705.05417 and 1204.2550 came back unreadable, and I know the other papers only from search summaries. NOT FOUND therefore means not found in these searches, not shown to be absent.

URLs:
- [Carlip review, 1705.05417](https://arxiv.org/abs/1705.05417)
- [Spectral Dimension of the Universe, hep-th/0505113](https://arxiv.org/pdf/hep-th/0505113): suggests "self-renormalizing" gravity through dimensional reduction
- [Diffusion in quantum geometry, 1204.2550](https://arxiv.org/pdf/1204.2550): links ultraviolet finiteness to a lower spectral dimension
- [Arzano and Calcagni, 1704.01141](https://arxiv.org/abs/1704.01141v2): the closest match on finiteness and spectral dimension
- [Power counting in Lifshitz spacetime, 1210.7833](https://arxiv.org/pdf/1210.7833)
- [Spectral dimensions and dimension spectra, 2005.14210](https://arxiv.org/pdf/2005.14210): relates spectral dimension to zeta-function poles
- [Asymptotic and exact expansions of heat traces, 1412.5100](https://ar5iv.arxiv.org/html/1412.5100)
- [Mellin transform](https://en.wikipedia.org/wiki/Mellin_transform)

**Worth keeping?** Marginally. It is correctly stated and does depend on the hypothesis, but the mathematics is elementary. Present it as a neat corollary, narrow the headline to one-loop integrals at zero external momentum, and say openly that the sum rule holds for any short-distance dimension below 4.
