# A spectral dimension of two at short distances sets the zeta-function threshold at s = 1, the value for a 2D Weyl law

- Hypothesis: #16 Spacetime becomes two-dimensional at short distance ([file](../../hypotheses/016-spacetime-becomes-two-dimensional-at-short-distance.md), [Lean](../../formal/H016.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [016-a-spectral-dimension-of-two-at-short-distances-sets-the-zeta-try3.lean](016-a-spectral-dimension-of-two-at-short-distances-sets-the-zeta-try3.lean)

## Result
Let P(σ) be the heat-kernel trace (the return probability). Its short-distance part gives one integral for each exponent s:

  Z(s) = ∫₀¹ σ^(s-1) P(σ) dσ.

Up to the factor Γ(s), Z(s) is the ultraviolet part of the spectral zeta function ζ(s) = Tr Δ^(-s). Each Z(s) is a one-loop quantity evaluated at coincident points, such as the regulated propagator of the operator Δ^(-s).

The result: if the spectral dimension tends to 2 as σ → 0⁺, then
- Z(s) is finite for every s > 1;
- Z(s) diverges for every s < 1.

So the ultraviolet abscissa of convergence of the zeta function is exactly 1. For a standard elliptic operator this abscissa equals d/2, where d is the Weyl-law dimension (the dimension read off from eigenvalue counting). The hypothesis therefore forces this second notion of dimension to equal 2 as well. For example, Z(3/2) is finite here, while in a classical 4D spacetime it diverges, because there Z(s) converges only for s > 2.

## How it follows from the hypothesis
1. **Tilt derivative.** Fix a constant D and set f_D(σ) = log P(σ) + (D/2) log σ. Its derivative is P'/P + D/(2σ), and 2σ times this equals D - d_S(σ). So f_D is nondecreasing wherever d_S ≤ D and nonincreasing wherever d_S ≥ D (`tilt_hasDeriv`, `slope_nonneg`, `slope_nonpos`).
2. **Power bounds on (0, a].** By the mean value theorem, step 1 gives:
   - P(σ) ≤ P(a) a^(D/2) σ^(-D/2) on any interval (0, a] where d_S ≤ D (`upper_bound`);
   - the reverse inequality on any interval (0, a] where d_S ≥ D (`lower_bound`).
   
   `rpow_form` converts the bound on logarithms into a bound on powers.
3. **Using the hypothesis.** Because d_S → 2 as σ → 0⁺:
   - for any D > 2 there is an a in (0, 1] with d_S ≤ D on (0, a] (`eventually_le`);
   - for any D < 2 there is an a in (0, 1] with d_S ≥ D on (0, a] (`eventually_ge`).
4. **Convergence for s > 1.** Take D = 1 + s, which is greater than 2. On (0, a] the integrand is at most C σ^((s-3)/2), and this is integrable because (s-3)/2 > -1. On [a, 1] the integrand is continuous, so it is integrable there too (`integ_of_le`).
5. **Divergence for s < 1.** Take D = 2s, which is less than 2. On (0, a] the integrand is at least C σ^(s-1-s) = C/σ. If Z(s) were finite, 1/σ would be integrable near 0, which `intervalIntegrable_inv_iff` rules out (`not_integ_of_ge`).

## Why the hypothesis is needed
- In the four-dimensional world `w2` (P = σ^(-2), d_S ≡ 4), the integrand at s = 2 is at least 1/σ. So Z(2) diverges and Result fails (`needs`).
- The limit value 2 is what puts the threshold at exactly s = 1. A short-distance limit d would put it at d/2.
- A spectral dimension that only dips below 4 at some scale says nothing about P as σ → 0, so it cannot give this result.

```lean
/-- Integrand of the short-distance part of the spectral zeta function,
`Γ(s) ζ(s) ⊇ ∫₀¹ σ^(s-1) P(σ) dσ`. -/
def zetaIntegrand (w : World) (s : ℝ) : ℝ → ℝ := fun σ => σ ^ (s - 1) * w.P σ

/-- The UV abscissa of convergence of the spectral zeta function is exactly `1`
(Weyl-law dimension `2`): convergent for every `s > 1`, divergent for every `s < 1`. -/
def Result (w : World) : Prop :=
  (∀ s : ℝ, 1 < s → MeasureTheory.IntegrableOn (zetaIntegrand w s) (Set.Ioc 0 1)) ∧
  (∀ s : ℝ, s < 1 → ¬ MeasureTheory.IntegrableOn (zetaIntegrand w s) (Set.Ioc 0 1))
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The core of the English claim agrees with the formal Result. Z(s) = ∫₀¹ σ^(s−1)P(σ)dσ converges for every s > 1 and diverges for every s < 1, so the UV abscissa is 1. But the English says more than Result does:
  - It says the hypothesis "forces" the Weyl-law dimension (the one read off from eigenvalue counting) to equal 2. Result says nothing about eigenvalues, discrete spectrum or a Weyl law. Getting from the heat-trace Mellin abscissa to eigenvalue counting needs a Tauberian theorem (Karamata) plus assumptions about the operator that `World` doesn't have. Since the hypothesis's own status line says "different definitions of dimension disagree," saying that spectral dimension forces a second notion of dimension to agree is exactly the kind of overreach to reject.
  - The statements about classical 4D spacetime ("Z(3/2) diverges there", "converges only for s > 2") are not part of Result. They come from the separate `needs`/w2 discussion.
  - Calling Z(s) a "one-loop quantity" or "regulated propagator" is decoration. The model contains no field theory.
- **FROM_WILD.** The hypothesis is actually used: without it the result fails, as w2 shows. But Result is just the hypothesis rewritten as a Mellin transform, and in a weaker form:
  - d_S → 2 means d log P / d log σ → −1, so P(σ) = σ^(−1+o(1)) as σ → 0⁺.
  - The convergence abscissa of ∫σ^(s−1)P near 0 is then the growth exponent of P, which is 1.
  - That step is a standard Abelian fact about Mellin transforms and heat traces. It needs only the order of growth of P, which is weaker than the hypothesis.
  - All the physics is in the hypothesis. The step to Result is textbook analysis that turns "spectral dimension 2" into "heat-trace exponent 1 / zeta abscissa d_S/2". It produces no new physical content and no new testable consequence. Not worth keeping.
- **NOVELTY.** The link between spectral dimension, heat-kernel trace and spectral zeta poles is standard: the leading pole or abscissa of ζ(s) sits at d/2 (heat-kernel asymptotics, Minakshisundaram–Pleijel / Weyl). For quantum spacetimes specifically, Eckstein & Trześniewski define the zeta function as a Mellin transform of the return probability. They note that in scale-invariant geometries the largest real part of its poles is half the spectral dimension, which is essentially this Result. Carlip's review gives the d_S → 2 background.
- **Search:** "spectral dimension heat kernel trace zeta function abscissa of convergence quantum gravity dimensional reduction". The Eckstein–Trześniewski paper above was the most direct hit. I ran one search only.

Sources:
- [Eckstein & Trześniewski, Spectral dimensions and dimension spectra of quantum spacetimes (arXiv:2005.14210)](https://arxiv.org/pdf/2005.14210)
- [Carlip, Dimension and dimensional reduction in quantum gravity (arXiv:1705.05417)](https://arxiv.org/abs/1705.05417)
- [Carlip, The Small Scale Structure of Spacetime (arXiv:1009.1136)](https://arxiv.org/pdf/1009.1136)
- [arXiv:0911.0401](https://arxiv.org/pdf/0911.0401)
