# Under an exact α dipole, the six sightlines of any orthogonal frame recover the full dipole strength

- Hypothesis: #31 Constants of nature vary across space ([file](../../hypotheses/031-constants-of-nature-vary-across-space.md), [Lean](../../formal/H031.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [031-under-an-exact-dipole-the-six-sightlines-of-any-orthogonal-f-try2.lean](031-under-an-exact-dipole-the-six-sightlines-of-any-orthogonal-f-try2.lean)

## Result
Let Δ(n) = α(n) − α(−n) be the antipodal asymmetry of the fine-structure constant along the line of sight n. A survey that observes both ends of an axis measures this quantity. If α has a true dipole, then there is one positive number P with three properties:

1. **Frame invariance.** Take any three mutually perpendicular unit sightlines e₁, e₂, e₃, in any orientation. Then Δ(e₁)² + Δ(e₂)² + Δ(e₃)² = P.
2. **Bound.** No single axis on the sky has Δ(n)² larger than P.
3. **Saturation.** Some axis has Δ(n)² = P exactly.

So the six sightlines of any orthogonal frame capture all of the anisotropy, whatever the frame's orientation. Their total equals the asymmetry along the most asymmetric axis on the sky. A survey laid out on an orthogonal frame therefore cannot miss or underestimate the dipole, even when the frame is badly misaligned with the dipole axis. In a world where α is the same in every direction, P would have to be 0, so the statement fails there.

## How it follows from the hypothesis
1. If n is a unit direction, so is −n, and dot(−n, d) = −dot(n, d) (`unit_neg`, `dot_neg_left`).
2. Apply the dipole law at n and at −n and subtract. The monopole α₀ cancels, leaving Δ(n) = 2α₀A(n·d) (`hdiff`).
3. Set P = 4α₀²A². P is positive because α₀ > 0 and A ≠ 0.
4. The Cauchy-Schwarz inequality, written out in components through the Lagrange identity, gives (n·d)² ≤ 1 for unit n and d (`cs`). So Δ(n)² = P(n·d)² ≤ P.
5. At n = d we have dot(d, d) = 1, so Δ(d)² = P.
6. For an orthonormal triad, let E be the matrix whose rows are the eᵢ. Then EEᵀ = 1. For a square matrix this forces EᵀE = 1, because det E is a unit, so Eᵀ is the two-sided inverse of E. Weight each of the nine entry equations of EᵀE = 1 by dⱼdₖ and add them. This gives Σᵢ(eᵢ·d)² = d·d = 1 (`frame_sum`), so Σᵢ Δ(eᵢ)² = P.

## Why the hypothesis is needed
Take the model world where α = 1/137 in every direction. There Δ(n) = 0 for every n, so the saturation clause forces P = 0, which contradicts P > 0. That world is a valid World, so the Result fails in it (`needs`). The result depends on the dipole being nonzero and on it being exactly linear in n·d. The frame identity holds because the squared projections of a pure dipole onto an orthonormal triad always add up to the same total.

```lean
/-- Antipodal asymmetry of α along the axis through `n`. -/
def asym (w : World) (n : Fin 3 → ℝ) : ℝ := w.alpha n - w.alpha (-n)

/-- Three mutually orthogonal unit sightlines. -/
def Orthonormal3 (e : Fin 3 → Fin 3 → ℝ) : Prop :=
  ∀ i j, dot (e i) (e j) = if i = j then 1 else 0

/-- There is a positive anisotropy budget P: every orthogonal triad of sightlines
measures exactly P in summed squared antipodal asymmetry, no single axis exceeds P,
and some axis attains it. -/
def Result (w : World) : Prop :=
  ∃ P : ℝ, 0 < P ∧
    (∀ e : Fin 3 → Fin 3 → ℝ, Orthonormal3 e → ∑ i, asym w (e i) ^ 2 = P) ∧
    (∀ n : Fin 3 → ℝ, IsUnit3 n → asym w n ^ 2 ≤ P) ∧
    (∃ n : Fin 3 → ℝ, IsUnit3 n ∧ asym w n ^ 2 = P)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English Result section gives the same three clauses as the Lean `Result`: (1) every orthonormal triad sums to the same P, (2) no axis exceeds P, (3) some axis reaches P, with P > 0. The extra wording ("a survey cannot miss or underestimate the dipole") is commentary, not a further formal claim. It also only holds in the idealized model: no noise, exact linear dipole, and both ends of every axis observed. Minor points, but the clauses match.

- **From the wild part: no.** Take away the wording and Result says: if f(n) = c + v·n with v ≠ 0, then the antipodal difference is 2v·n. Squared projections of a vector onto an orthonormal basis sum to |v|² (Parseval/Pythagoras). The largest single projection is at most |v|² (Cauchy-Schwarz), and the axis along v reaches it. Plug in v = α₀A·d and P = 4α₀²A².
  - This holds for any function on the sphere that is exactly linear in direction: CMB temperature, radio source counts, anything. Nothing in it is specific to α, the equivalence principle, or chemistry.
  - The hypothesis is used only to say "f is linear in n·d". Its wild part ("α actually varies", i.e. A ≠ 0) is used for just one thing: making P > 0, which rules out the trivial case P = 0.
  - The `needs` model (constant α) shows only that a strict-positivity clause fails when the amplitude is zero. That is decorative, not physics.
  - Steps 6–7 (EEᵀ = I ⇒ EᵀE = I, then Σ(eᵢ·d)² = |d|²) are standard linear algebra.
  - It is effectively a restatement of the hypothesis: "α is a dipole, so it has a dipole vector, whose length is the same in every basis."

- **Novelty: known.** It is a textbook identity: a vector's norm is the same in every orthonormal basis, and the projection onto any unit axis is at most the norm. Cosmic dipole papers routinely compute the dipole amplitude as the norm of its Cartesian components, e.g. [arXiv 2509.20651](https://arxiv.org/pdf/2509.20651). Related estimator background: [arXiv 2010.08366](https://arxiv.org/pdf/2010.08366), [arXiv 2505.23526](https://arxiv.org/pdf/2505.23526). One search found no paper pairing this exact antipodal-difference framing with α, but none would be needed: the result has no physics content beyond Parseval.

- **Verdict: not worth keeping.** It is correct and trivial, and it doesn't depend on the speculative claim.
