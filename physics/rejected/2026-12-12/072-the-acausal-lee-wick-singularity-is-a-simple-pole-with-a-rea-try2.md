# The acausal Lee-Wick singularity is a simple pole with a real, nonzero residue, located above the light mass

- Hypothesis: #72 Effects precede causes at LHC scale ([file](../../hypotheses/072-effects-precede-causes-at-lhc-scale.md), [Lean](../../formal/H072.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [072-the-acausal-lee-wick-singularity-is-a-simple-pole-with-a-rea-try2.lean](072-the-acausal-lee-wick-singularity-is-a-simple-pole-with-a-rea-try2.lean)

## Result
For every species i there is a point z in the open upper half of the complex energy plane with Re z > m_i, and a real number R ≠ 0, such that the energy-plane propagator splits as

G_i(E) = H(E) + R/(E − z),

where H is continuous at z. So the singularity at z is a simple pole of definite nonzero strength R. It is not removable, not essential, and not cancelled by other poles sitting at the same point. In the time domain, a pole at z with Im z > 0 contributes R·e^{−izt} for t < 0. That is an advanced signal whose amplitude stays nonzero: it falls off like e^{(Γ/2)t} into the past and appears before its source.

## How it follows from the hypothesis
1. Pick any point z. Group the extra poles into those sitting exactly at z and the rest. List induction (`split_sum`) gives Σ r_q/(E − pos_q) = Σ_{pos_q ≠ z} r_q/(E − pos_q) + R_z/(E − z), where R_z = Σ_{pos_q = z} r_q is real. This identity holds for every E, including E = z under Lean's convention 1/0 = 0 (`decomp`).
2. Take z = pos of the Lee-Wick partner from the hypothesis. Then Im z > 0, so z is not the real light mass m_i. The remainder H(E) = 1/(E − m_i) + Σ_{pos_q ≠ z} r_q/(E − pos_q) is a finite sum of functions, each continuous at z (`rest_cont`, `sum_cont`).
3. Suppose R_z = 0. Then G_i = H everywhere. By continuity, ‖H(E)‖ < ‖H(z)‖ + 1 on a δ-ball around z. But the acausality clause `PoleAt (energyPropagator w i) z` gives a point in that ball where ‖G_i‖ exceeds ‖H(z)‖ + 1. That is a contradiction, so R_z ≠ 0.
4. The modelling axiom pos.re = mass and the partner's mass ordering together give Re z = M > m_i.

## Why the hypothesis is needed
The argument uses the acausality clause itself: the propagator really is singular at an upper-half-plane point. In the ordinary world with no partner, G(E) = 1/(E − 1). If G = H + R/(E − z) with Im z > 0 and H continuous at z, then (E − z)(1/(E − 1) − H(E)) tends to 0 as E → z. But for E ≠ z that expression equals R, so R = 0. That is the theorem `needs`.

```lean
def Result (w : World) : Prop :=
  ∀ i : Fin w.n, ∃ z : ℂ, 0 < z.im ∧ w.lightMass i < z.re ∧
    ∃ R : ℝ, R ≠ 0 ∧ ∃ H : ℂ → ℂ, ContinuousAt H z ∧
      ∀ E : ℂ, energyPropagator w i E = H E + (R : ℂ) / (E - z)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The core English claim matches Result. Result gives a point z with Im z > 0, Re z > m_i, a real R ≠ 0, and H continuous at z with G = H + R/(E−z). That is a simple pole of nonzero strength at z. But the English goes further than the theorem. It says the pole contributes R·e^{−izt} for t < 0, an "advanced signal" that "falls off like e^{(Γ/2)t}" and "appears before its source". Result contains no time domain, no Fourier transform and no width Γ. It also does not say z is the partner's position or that Im z = Γ/2. On the instruction "no more", this is a NO.
- **FROM_WILD:** The proof only rearranges what the hypothesis already says.
  - `energyPropagator` is defined as 1/(E−m) plus a finite sum of r_q/(E−pos_q) terms with real r_q. Basic algebra makes any such function equal to "continuous part + (sum of residues at z)/(E−z)" at any point z.
  - The hypothesis already asserts that pos.im > 0 and that `PoleAt` holds at that point. The proof's only step beyond algebra is that a genuine singularity of a finite sum of simple poles must have a nonzero combined residue. That is elementary complex analysis.
  - Re z > m_i comes straight from the modelling axiom pos.re = mass plus the stated mass ordering.
  - The UV-finiteness and wrong-sign clauses are never used, so the parts that would solve the hierarchy problem play no role.
  - Result is therefore a weaker restatement of the 0 < pos.im and `PoleAt` clauses. The `needs` check (plainWorld fails Result) only shows that Result asserts an upper-half-plane singularity, which is exactly what the hypothesis assumed.
- **NOVELTY:** Lee–Wick partners are standardly described as simple poles at complex-conjugate positions, M ± iΓ/2, with nonzero residue, and the upper-half-plane pole is the textbook source of microscopic acausality. This is in Grinstein–O'Connell–Wise ([0704.1845](https://arxiv.org/abs/0704.1845)) and earlier work by Lee–Wick and Coleman. Donoghue–Menezes go further and question whether the pair picture is even the right description near the physical region.
  - Search: "Lee-Wick partner complex conjugate pole upper half plane simple pole residue acausality"
  - [Massive poles in Lee-Wick QFT (1812.03603)](https://arxiv.org/abs/1812.03603v2)
  - [Unitarity, Lorentz invariance and causality in Lee-Wick theories (0810.1928)](https://arxiv.org/pdf/0810.1928)
  - [Ghost problems from Pauli-Villars to fourth-order QG (2004.00376)](https://arxiv.org/pdf/2004.00376)
  - [Causality, unitarity and stability in QG (2206.04072)](https://arxiv.org/pdf/2206.04072)
  - [Superrenormalizable QG with complex ghosts (1512.07600)](https://arxiv.org/pdf/1512.07600)
- **Verdict:** Don't keep it. The result is a tautology about how the model is built, and its English overstates it with a time-domain claim the theorem doesn't contain.
