# A 2-to-4 dimensional flow forces a finite crossover scale with d_S = c and a matching global bound on the return probability

- Hypothesis: #16 Spacetime becomes two-dimensional at short distance ([file](../../hypotheses/016-spacetime-becomes-two-dimensional-at-short-distance.md), [Lean](../../formal/H016.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [016-a-2-to-4-dimensional-flow-forces-a-finite-crossover-scale-wi-try3.lean](016-a-2-to-4-dimensional-flow-forces-a-finite-crossover-scale-wi-try3.lean)

## Result
Take any world whose spectral dimension tends to 2 at short distances and to 4 at long distances. The long-distance part is already built into `World`. Pick any target dimension c with 2 < c < 4. Then there is a finite diffusion scale σ* > 0 with two properties:

1. **Global bound.** The return probability obeys P(σ) ≤ C_c · σ^(-c/2) at every scale σ > 0, where C_c = σ*^(c/2) P(σ*). The bound holds from the Planck regime all the way to the classical regime, and it is attained at σ*.
2. **Crossover.** At that same scale the spectral dimension is exactly c: d_S(σ*) = c.

For example, c = 3 gives a definite scale where the effective spacetime is exactly three-dimensional. That scale is also where σ^(3/2) P(σ) reaches its maximum.

The result does not assume that d_S is continuous. The model only says P is differentiable, so P' (and with it d_S) may be discontinuous, and the plain intermediate value theorem does not apply. The crossover comes from a global maximum argument instead.

## How it follows from the hypothesis
Fix c in (2, 4) and set g(σ) = σ^(c/2) P(σ).

1. **Derivative of g (`g_deriv`).** For σ > 0, g'(σ) = σ^(c/2 - 1) P(σ) · (c/2 - d_S(σ)/2). The prefactor σ^(c/2 - 1) P(σ) is strictly positive, so g' has the same sign as c - d_S(σ).
2. **Short distances, using the hypothesis.** d_S → 2 < c as σ → 0⁺, so there is u > 0 with d_S < c on (0, u). Choose δ in (0, u). Then g' > 0 on (0, δ), so g is monotone on (0, δ] and g(σ) ≤ g(δ) for every σ ≤ δ.
3. **Long distances, using `ir_four`.** d_S → 4 > c as σ → ∞, so d_S > c for σ ≥ M. Take N ≥ max(M, u + 1). Then g' < 0 on (N, ∞), so g is antitone on [N, ∞) and g(σ) ≤ g(N) for every σ ≥ N.
4. **Compactness.** g is continuous on [δ, N], so it attains a maximum there at some point σ*.
5. **Global maximum.** Steps 2 to 4 together give g(σ) ≤ g(σ*) for all σ > 0. This is the global bound.
6. **Fermat's rule.** σ* > 0 lies in the open set (0, ∞) and is a global maximum there, so it is a local maximum and g'(σ*) = 0. The prefactor is positive, so c/2 - d_S(σ*)/2 = 0, which gives d_S(σ*) = c.

## Why the hypothesis is needed
Take the world w2 with P = σ^(-2). It is a valid `World`: its d_S equals 4 at every scale. But d_S never equals 3, so `Result` fails at c = 3. The bound fails too, because σ^(3/2) P = σ^(-1/2) is unbounded as σ → 0.

The short-distance reduction is exactly what stops g from growing near σ = 0. Without it, g can keep growing toward short distances and never reach a maximum. Then there is no crossover scale and no uniform bound.

```lean
/-- For every intermediate dimension `c ∈ (2,4)` there is a finite diffusion scale `s`
at which the spectral dimension equals `c` exactly, and at which `σ^(c/2) P(σ)` attains
its global maximum over all scales, giving the uniform bound
`P σ ≤ (s^(c/2) P s) σ^(-c/2)` for all `σ > 0`. -/
def Result (w : World) : Prop :=
  ∀ c : ℝ, 2 < c → c < 4 →
    ∃ s : ℝ, 0 < s ∧
      (∀ σ : ℝ, 0 < σ → σ ^ (c / 2) * w.P σ ≤ s ^ (c / 2) * w.P s) ∧
      specDim w s = c
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English says the same thing as `Result`. For each c in (2,4) there is an s > 0 where σ^(c/2)·P(σ) reaches its global maximum, which gives P ≤ C_c·σ^(-c/2) with equality at s, and where d_S(s) = c. The note "does not assume d_S continuous" is accurate. "Take any world whose d_S → 2 in the UV" matches `Hypothesis w → Result w`. No overclaim found.

- **From the wild part: no, because the result is the hypothesis plus Darboux's theorem.** Write L(t) = log P(e^t). Then d_S = −2·dL/dt, so d_S is a derivative. Derivatives take every intermediate value (Darboux's theorem), and that holds even when they are discontinuous. The proof's argument (maximise g, then apply Fermat's rule) is the standard textbook proof of Darboux's theorem.
  - **Crossover part.** This just says "if the dimension runs from 2 to 4, it passes through every value in between." It adds nothing physical beyond the two limits, one assumed and one built into `World`.
  - **Bound part.** It restates the same fact: log g = (c/2)·t + L(t), whose slope (c − d_S)/2 is positive for small σ and negative for large σ. So g has an interior maximum.
  - **How the hypothesis is used.** It is not decorative, since `w2` shows the result fails without it. But it only supplies a boundary condition for the endpoints; it does no other work. It is used in full, so `Result` is not a special case of it. Still, the consequence is a generic fact about any smooth monotone-type flow between two fixed points, not something specific to quantum gravity. The intermediate-value step works with any UV value other than 2, as long as c lies strictly between the two limits.
  - **The bound is weak and depends on the model.** C_c is not computed or tied to ℓ_Planck, so nothing new can be tested.
  - **Hostile verdict: discard.** The Lean is fine, but the physics content is close to zero.

- **Novelty.** The crossover is standard in the literature: d_S profiles running continuously from 2 to 4, with a transition scale near the Planck length, appear in CDT and in other models. For example:
  - Ambjørn et al. report d_S rising from about 2 to about 4 with diffusion time ([arXiv:1406.4531](https://arxiv.org/pdf/1406.4531)).
  - Calcagni discusses the same profile ([arXiv:1204.2550](https://ar5iv.arxiv.org/html/1204.2550), [arXiv:1209.1110](https://arxiv.org/pdf/1209.1110)).
  - A d_S ≈ 2 → 4 crossover scale also appears near black holes ([arXiv:1108.4686](https://arxiv.org/pdf/1108.4686)).
  - Related: [arXiv:1408.0199](https://arxiv.org/pdf/1408.0199), [arXiv:1803.10289](https://arxiv.org/pdf/1803.10289.pdf), [PRD86 044021](https://pure.mpg.de/pubman/item/item_1462129_3/component/file_1711825/PRD86_044021.pdf).

  I found no paper that states the sup-bound σ^(c/2)·P ≤ C_c in exactly this form. It is an immediate rewording of the same fact plus Darboux, so I'm counting the result as KNOWN.

- **Searches:** "spectral dimension flow 2 to 4 crossover scale return probability bound heat kernel intermediate dimension" (standard mode).
