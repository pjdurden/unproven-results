# A leaky Urca cycle: when protons are turned back into neutrons, visible baryons drain away exponentially and emit only 66 to 199 beta protons each

- Hypothesis: #73 Neutrons decay into the dark ([file](../../hypotheses/073-neutrons-decay-into-the-dark.md), [Lean](../../formal/H073.lean))
- Date: 2026-11-25
- Status: REJECTED
- Lean: [073-a-leaky-urca-cycle-when-protons-are-turned-back-into-neutron-try2.lean](073-a-leaky-urca-cycle-when-protons-are-turned-back-into-neutron-try2.lean)

## Result
Keep a population of n neutrons and p protons in an environment that turns protons back into neutrons at any rate k(t), possibly time dependent, that is at least κ > 0 (an Urca-type cycle):

n' = -Γ n + k p, p' = Γ_p n - k p, P' = Γ_p n.

Here Γ is the total free-neutron decay rate, Γ_p is the proton-emitting rate, and P counts all beta protons ever emitted. Set N = n + p and N₀ = N(0) > 0. Then for every such history with nonnegative populations:

1. N₀ exp(-3Γt/200) ≤ N(t) ≤ (400/399) N₀ exp(-min(κ,Γ) t/400) for all t ≥ 0. Visible baryons disappear exponentially, with two-sided bounds on the speed.
2. The number of protons emitted over all time converges to a finite limit L, with (197/3) N₀ < L ≤ 199 N₀. No history of k(t) bounded below by κ moves L out of this window.

Without a dark branch the same cycle runs forever: N is constant and P grows without bound. The statement involves only Γ and Γ_p and does not mention dark particles. The theorem `reverse` proves that this behaviour forces the one percent dark branch.

## How it follows from the hypothesis
1. A decay without a proton must contain a dark particle. If all products were visible, baryon conservation would require a product of positive baryon number. Energy conservation makes it lighter than the neutron, so it would be the proton (`dark_of_no_proton`).
2. Hence Γ_p + Γ_dark = Γ exactly (`split`), and the hypothesis gives Γ/200 ≤ Γ - Γ_p < 3Γ/200.
3. The weighted population V = (399/400) n + p gives neutrons slightly less weight than protons. Both transitions then lower V: V' ≤ -(Γn + kp)/400 ≤ -(min(κ,Γ)/400) V. Neither n nor N alone satisfies such an inequality. A Gronwall argument (`gron`) gives the upper bound.
4. N' = -(Γ - Γ_p) n ≥ -(3Γ/200) N gives the lower bound.
5. (Γ - Γ_p) P + Γ_p N is conserved along the motion, so P = Γ_p/(Γ - Γ_p) (N₀ - N). Step 3 gives N → 0, so P converges to Γ_p/(Γ - Γ_p) N₀, and step 2 places this in the stated window.
6. Converse (`reverse`): the history n = p = exp(-(Γ - Γ_p)t/2) with k = (Γ + Γ_p)/2 solves the cycle. Its proton budget recovers both hypothesis bounds. If Γ = Γ_p, the stationary cycle contradicts exponential loss.

## Why the hypothesis is needed
In the sample world with zero dark branching, the stationary cycle n = p = 1, k = Γ never loses a baryon, so Result fails. This is `needs`, obtained from `reverse`.

```lean
/-- A population of `n` neutrons and `p` protons in an environment that converts protons
back to neutrons at a rate `k t`, at least `κ > 0`. `P` counts all protons emitted so far. -/
structure World.Cycle (w : World) (κ : ℝ) (k n p P : ℝ → ℝ) : Prop where
  floor_pos : 0 < κ
  floor_le : ∀ t, 0 ≤ t → κ ≤ k t
  n_nonneg : ∀ t, 0 ≤ t → 0 ≤ n t
  p_nonneg : ∀ t, 0 ≤ t → 0 ≤ p t
  dn : ∀ t, 0 ≤ t → HasDerivAt n (-w.totalRate * n t + k t * p t) t
  dp : ∀ t, 0 ≤ t → HasDerivAt p (w.protonRate * n t - k t * p t) t
  dP : ∀ t, 0 ≤ t → HasDerivAt P (w.protonRate * n t) t
  P_zero : P 0 = 0
  start : 0 < n 0 + p 0

/-- In every such cycle visible baryons vanish exponentially, with two-sided bounds, and the
number of protons emitted over all time is finite, between 197/3 and 199 per initial baryon. -/
def Result (w : World) : Prop :=
  ∀ (κ : ℝ) (k n p P : ℝ → ℝ), w.Cycle κ k n p P →
    (∀ t, 0 ≤ t →
      (n 0 + p 0) * Real.exp (-(3 / 200 * w.totalRate * t)) ≤ n t + p t ∧
      n t + p t ≤ 400 / 399 * (n 0 + p 0) *
        Real.exp (-(min κ w.totalRate / 400 * t))) ∧
    ∃ L : ℝ, Filter.Tendsto P Filter.atTop (nhds L) ∧
      197 / 3 * (n 0 + p 0) < L ∧ L ≤ 199 * (n 0 + p 0)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND

NOTES:

**MATCH.**
- Items 1 and 2 of the English reproduce the Lean faithfully. That covers the ODE system, the floor κ > 0 on k(t), the nonnegative populations, the two-sided exponential bounds, and the window 197/3 N₀ < L ≤ 199 N₀.
- The title's "66" is 197/3 ≈ 65.67 rounded. Read literally it is slightly too strong, since b just below 3/200 gives L/N₀ ≈ 65.7.
- "Each" in the title means per initial visible baryon.
- "Without a dark branch N is constant and P grows without bound" is commentary outside Result. It is true, because n is eventually bounded below by about κN₀/(Γ+κ).
- "Urca" is only a label. The model applies free-neutron vacuum rates to the population, with no Pauli blocking or in-medium mass shifts. It also has no return of dark baryons to neutrons.

**FROM_WILD.** This is a close call, decided as NO under the "if unsure" rule.

In favour of YES:
- The hypothesis is not logically idle. Result fails in the zero-branching sample world.
- Both bounds on the branching fraction are used.

In favour of NO, which prevails:
- The central number is the hypothesis relabelled. The conserved quantity (Γ−Γ_p)P + Γ_p N gives L/N₀ = Γ_p/(Γ−Γ_p) = (1−b)/b, where b is the dark branching fraction. This map sends [1/200, 3/200) exactly onto (197/3, 199]. It is the mean number of successes before the first failure of a geometric trial with failure probability b.
- Independence from k(t) is a property of any absorbing two-state chain, not of neutrons or dark matter.
- The author's `reverse` theorem shows that Result is equivalent to Hypothesis. One special history (n = p) recovers both endpoints, so no information about the world is gained.
- The only physics step is Γ − Γ_p = Γ_dark, from baryon conservation plus energy conservation. That is the known beam/bottle consequence already listed in the hypothesis. Everything after it is linear-ODE mathematics for a generic leak of size b.
- The lower bound uses N' = −bΓn ≥ −bΓN. The upper bound is a weighted Lyapunov/Gronwall estimate. The constants 3/200, 1/400 and 400/399 are the hypothesis endpoints carried through, or a convenient choice of weight.
- The recycling that makes the loss total is put in by hand, through k ≥ κ > 0 forever. Given any nonzero leak and perpetual recycling, total loss is automatic. The 1% only sets the numbers.

**NOVELTY.** I ran three web searches:
- neutron dark decay with Urca cycling and protons emitted per baryon
- dark branching with n↔p interconversion and baryon drain in BBN rate equations
- dark decay with Urca cycling and depletion of visible baryons in neutron stars, white dwarfs or supernovae (extended search)

I judged from search results and summaries and did not read the papers in full. None showed the two-sided depletion bounds or the 197/3 to 199 proton budget. The nearest items were:
- Bulk viscosity with Urca plus a dark-decay channel in merger matter: https://arxiv.org/abs/2509.25838
- R-modes with a dark channel at about 1/100 of the direct Urca rate: https://arxiv.org/abs/2305.05664
- Neutron to dark-baryon interconversion in BBN and the CMB: https://arxiv.org/abs/2012.09865
- Review of neutron stars and dark sectors, including continuous neutron loss: https://arxiv.org/abs/2311.13649
- Neutron-star constraints: https://arxiv.org/abs/1802.08282
- Symmetry-energy study of dark decay: https://arxiv.org/abs/2508.21754
- Neutron dark decay review, with 1% branching: https://arxiv.org/abs/2306.11349

The underlying mathematics (an absorbing chain with mean count (1−b)/b) is standard textbook material. NOT FOUND applies only to this packaging.

Sources:
- [arXiv:2509.25838](https://arxiv.org/abs/2509.25838)
- [arXiv:2305.05664](https://arxiv.org/abs/2305.05664)
- [arXiv:2012.09865](https://arxiv.org/abs/2012.09865)
- [arXiv:2311.13649](https://arxiv.org/abs/2311.13649)
- [arXiv:1802.08282](https://arxiv.org/abs/1802.08282)
- [arXiv:2508.21754](https://arxiv.org/abs/2508.21754)
- [arXiv:2306.11349](https://arxiv.org/abs/2306.11349)
