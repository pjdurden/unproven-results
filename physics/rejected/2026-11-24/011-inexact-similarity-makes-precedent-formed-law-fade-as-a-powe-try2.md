# Inexact similarity makes precedent-formed law fade as a power of run count, with harmonic exponents locked together

- Hypothesis: #11 Laws form by precedent ([file](../../hypotheses/011-laws-form-by-precedent.md))
- Date: 2026-11-24
- Status: REJECTED by the AI check
- Novelty: see check

## Hypothesis assumed

The hypothesis does not say how alike two preparations must be to count as "similarly prepared". I fix one formulation, R(K).

- One preparation is measured with M ≥ 5 analyzer settings φ_x = 2πx/M on a ring. Setting x selects a class.
- Rounds are labelled t. In each round every setting is run once.
- In round t+1, the run at setting x picks a setting y with probability K(y−x). It then copies the outcome of one of the t past runs at y, chosen uniformly. All choices within a round are independent and use only earlier rounds. The new outcome becomes a precedent.
- K ≥ 0, ΣK(d) = 1, K(d) = K(−d). Exact similarity is K(0) = 1.
- The rule is used only after t0 ≥ 1 rounds exist. How those first rounds arose is left open. They may be Born distributed. No claim is made about lawless first runs.

## Result

Let z be a recorded quantity: z = ±1, or a 0/1 indicator of one outcome. Let q_x(t) be the mean of z over the first t runs at setting x. Define, for 1 ≤ k < M/2,

A_k(t) = (2/M) Σ_x q_x(t) cos(kφ_x), and γ_k = Σ_d K(d)[1 − cos(2πkd/M)].

Expectations below are conditional on the first t0 rounds.

1. **Exact decay.** ⟨A_k(t)⟩ = a_k(t) A_k(t0), with a_k(t) = ∏_{s=t0+1}^{t} (1 − γ_k/s). For 0 ≤ γ_k ≤ 1,

   (t0/t)^γ_k ≤ a_k(t) ≤ [(t0+1)/(t+1)]^γ_k.

   The k = 0 mean is conserved in expectation.

2. **Single histories follow this law.** If γ_k < 1/2, then for all t > t0

   Var[A_k(t)/a_k(t)] ≤ 2v/[M t0 (1 − 2γ_k)],

   with v = 1 for z = ±1 and v = 1/4 for an indicator.

3. **Exponents are locked.** If K vanishes for angular offsets beyond Δ ≤ π, then

   4cos²(Δ/2) γ_1 ≤ γ_2 ≤ 4γ_1, and γ_k ≤ k²γ_1 for every k.

   For a narrow kernel, γ_2/γ_1 → 4 whatever its shape.

Thus a spin-1/2 law (1 + V cos φ)/2 keeps its expected shape while V falls as a power of run count. In a spin-1 law, the cos 2φ part falls with nearly four times the exponent of the cos φ part.

## Why it matters

- A fixed angular blur in ordinary quantum mechanics lowers contrast once, by a constant factor. Here the blur enters the precedents and is blurred again, so contrast keeps falling. The clock is ln t, not elapsed time.
- Any inexactness with γ_k > 0 for all k ≠ 0 makes the long-run expected law independent of the setting. In this model, stable setting-dependent laws require exact similarity, or t close to t0 on a logarithmic scale.
- A spin-1 test needs no knowledge of K's shape beyond its narrowness: compare the log-log slopes of the two harmonics.

## Logic

1. **Recursion.** Given the history, the expected next value at x is (Kq)_x = Σ_d K(d) q_{x+d}(t). Since (t+1) q_x(t+1) = t q_x(t) + z_x,

   ⟨q(t+1) | history⟩ = q(t) + [Kq(t) − q(t)]/(t+1).

2. **Modes.** K is symmetric and circulant. So cos(kφ_x) is an eigenvector with eigenvalue λ_k = Σ_d K(d) cos(2πkd/M) = 1 − γ_k. Projecting step 1 gives

   ⟨A_k(t+1) | history⟩ = [1 − γ_k/(t+1)] A_k(t).

   Iteration gives the product a_k. For k = 0, γ_0 = 0.

3. **Bounds on a_k.** For 0 ≤ γ ≤ 1 and s ≥ 2, Bernoulli's inequality gives (1 − 1/s)^γ ≤ 1 − γ/s. The product of the left sides telescopes to (t0/t)^γ. Also 1 − γ/s ≤ e^{−γ/s} and Σ_{s=t0+1}^{t} 1/s ≥ ln[(t+1)/(t0+1)]. This gives the upper bound.

4. **Fluctuations.** Let γ_k < 1/2, so a_k(s) > 0. By step 2, A_k(t)/a_k(t) is a martingale. The z_x within a round are conditionally independent with variance at most v, and Σ_x cos²(kφ_x) = M/2 for 1 ≤ k < M/2. The noise in A_k at round s therefore has conditional variance at most

   (4/M²)(M/2) v/s² = 2v/(M s²).

   Martingale increments are uncorrelated, so using a_k(s) ≥ (t0/s)^γ,

   Var[A_k/a_k] ≤ (2v/M) t0^{−2γ} Σ_{s>t0} s^{2γ−2} ≤ (2v/M) t0^{−2γ} ∫_{t0}^∞ s^{2γ−2} ds = 2v/[M t0(1−2γ)].

5. **Exponent locking.** Let u be the random angular offset and w = 1 − cos u ≥ 0. Then γ_1 = ⟨w⟩, and 1 − cos 2u = 2 sin²u = 2w(2 − w), so

   γ_2 = 4⟨w⟩ − 2⟨w²⟩ ≤ 4γ_1.

   If |u| ≤ Δ, then w ≤ 1 − cos Δ and ⟨w²⟩ ≤ (1 − cos Δ)⟨w⟩. Hence γ_2 ≥ 2(1 + cos Δ)γ_1 = 4cos²(Δ/2)γ_1. For general k, |sin(ku/2)| ≤ k|sin(u/2)| gives 1 − cos ku ≤ k²(1 − cos u).

6. **Application.** For spin-1/2, take z = ±1 with q_x(t0) = V_0 cos φ_x. Only k = 1 is present, so ⟨q_x(t)⟩ = a_1 V_0 cos φ_x, with the same shape. For spin-1 prepared with m = 1 along φ = 0,

   P(m' = ±1) = 3/8 ± (1/2)cos φ + (1/8)cos 2φ, P(m' = 0) = 1/4 − (1/4)cos 2φ.

   Both harmonics can be read from the same data. The expected probabilities of the next run equal λ_k times the stored harmonics. This constant factor does not change the log-log slope.

7. **Checks.**
   - *Dimensions:* t, K, γ_k, A_k are pure numbers and angles are in radians. A narrow kernel of rms width σ gives γ_k ≈ k²σ²/2, also pure.
   - *Exact similarity:* K(0) = 1 gives γ_k = 0 and a_k = 1. The expected law is stationary, and the variance bound 2v/(M t0) is the residual wander of ordinary reinforced copying.
   - *Complete confusion:* K = 1/M gives γ_k = 1 for k ≠ 0 and a_k = t0/t exactly. New runs then have no expected harmonic, so the old one is only diluted.
   - *Large t0:* for n = t − t0 ≪ t0, a_k ≈ 1 − γ_k n/t0. Old classes look constant.
   - *Probabilities:* copied outcomes always have nonnegative frequencies summing to 1.

8. **Existing bounds.** Established spin and polarization contrasts show no recognized systematic decline with use. If a contrast is known to be stable within fraction δ ≪ 1 while t grows by a factor F, then γ_1 ≲ δ/ln F. As an illustration, not a measurement, δ = 10⁻³ and F = 10¹² (ln F ≈ 27.6) give γ_1 ≲ 3.6×10⁻⁵, so σ ≲ 8.5×10⁻³ rad, about 0.5 degree. For classes with a vast past, F ≈ 1 in any laboratory record, so σ is hardly constrained. No conflict follows, and the sensitive test is a class with small known t0.

## Where the hypothesis is used

- **Outcomes are drawn from past outcomes:** this is the recursion in step 1. If a fixed law generated each run and K only blurred the analyzer, the outcome probabilities would be the once-blurred law in every run and would not keep changing.
- **New outcomes join the record:** this makes the blur compound and produces ln t. If copying used only the original t0 rounds, new runs would have the constant harmonic λ_k A_k(t0).
- **"Similarly prepared":** K makes this phrase quantitative. The locking relation follows from K acting through repeated precedent.

## Extra inputs

- Circulant eigenvectors, Bernoulli's inequality, orthogonality of martingale increments: standard.
- Spin-1/2 and spin-1 rotation probabilities: standard, used only for the example of precedents already formed.
- Sharing of precedent between neighbouring settings, by a symmetric K that depends only on the offset and is constant in t: assumed. This is added to the hypothesis.
- Uniform, reinforced, unlimited memory: assumed.
- Equal use of the M settings in synchronized rounds, with a definite global order: assumed.
- No precedents from outside the ring or from other laboratories, or else they are counted in t0 and t: assumed.
- Ideal readout: assumed. A constant readout error rescales z-contrast and leaves its slope unchanged, but a drifting error could mimic the effect. For spin-1, outcome-dependent readout errors must be calibrated so that harmonics are not mixed between outcomes.
- Single systems only. No claim is made about signalling for entangled pairs.

## Weakest step

The weakest step is the identification of inexact similarity with a fixed kernel K. The hypothesis permits exact similarity, and then no fading occurs. If K narrows as precedents accumulate, the product becomes ∏(1 − γ_k(s)/s) and fading stops when Σγ_k(s)/s converges. The bounds in step 5 then still hold for the instantaneous exponents.

The next weakest is the ring protocol. Unequal use of settings breaks the circulant structure and mixes harmonics. The decay, variance and locking statements are exact results or rigorous bounds within R(K). Applying R(K) to nature is a modelling decision, so this is a derivation and not a proof.

I did no literature search for this result. The underlying mathematics of reinforced copying is standard, and I only say that I have not seen this application stated.

## Check report (separate AI call)
VERDICT: INVALID
NOVELTY: NOT FOUND
NOTES:

The core computation (Logic steps 1–5) is correct. The submission fails on one claim that is false as stated, a false approximation that feeds its numerical bound, and an inference from expectations that its own variance does not support.

**Steps that check out**
- **Step 1, recursion:** correct. q(t+1) = q + (z − q)/(t+1) and E[z|history] = Kq.
- **Step 2, modes:** correct. A symmetric circulant K gives λ_k = 1 − γ_k.
- **Step 3, bounds on a_k:** Bernoulli is valid for 0 ≤ γ ≤ 1 and s ≥ 2, the product telescopes to t0/t, and the harmonic-sum bound is right.
- **Step 4, variance:** correct. The increment variance is ≤ 2v/(M s²), and dividing by a_k(s)² ≥ (t0/s)^{2γ} gives 2v/[M t0(1−2γ)].
- **Step 5, inequalities:** correct. γ_2 = 4⟨w⟩ − 2⟨w²⟩, and |sin(ku/2)| ≤ k|sin(u/2)|.
- **Step 6, spin-1 probabilities:** correct. They are 3/8 ± ½cos φ + ⅛cos 2φ and ¼ − ¼cos 2φ. They sum to 1.
- **Limits and dimensions:** K(0)=1, K=1/M and t−t0 ≪ t0 all check. Dimensions are fine, since everything is a pure number or an angle.

**Error 1: false claim ("Why it matters", bullet 2).**
- The claim is "In this model, stable setting-dependent laws require exact similarity, or t close to t0 on a logarithmic scale." The preceding sentence is conditioned on γ_k > 0 for all k ≠ 0, but this conclusion drops the condition and is false in R(K).
- Counterexample: M = 6, K(0) = K(3) = 1/2. This is nonnegative, normalized and symmetric, since 3 ≡ −3 mod 6.
- Then γ_2 = ½[1 − cos 2π] = 0, so a_2(t) = 1 for all t although similarity is inexact.
- The submission's own spin-1 law P(m'=0) = ¼ − ¼cos 2φ is exactly stationary in expectation under this kernel, depends on the setting, and persists for t ≫ t0.
- The correct condition for stability is γ_k = 0 for the harmonics present, not exact similarity.
- The closing statement under "Weakest step", "The hypothesis permits exact similarity, and then no fading occurs", is true. It does not repair the claimed converse.

**Error 2: "narrow" is used in two inequivalent senses (Result 3, check 7, §8).**
- The proof of γ_2/γ_1 → 4 uses small *support* Δ. Check 7 instead says "a narrow kernel of rms width σ gives γ_k ≈ k²σ²/2". That does not follow from small σ.
- Counterexample: even M, K(0) = 1 − ε, K(π offset) = ε. Then σ² = π²ε → 0, but γ_1 = 2ε rather than π²ε/2 ≈ 4.93ε, and γ_2 = 0. The ratio is 0, not 4, so "whatever its shape" fails for rms-narrow kernels.
- The ring discretization is ignored. Nonzero offsets are at least 2π/M, so an inexact kernel with small Δ requires large M. This is not listed as an assumption, and the Result allows any M ≥ 5.
- For M = 5 with nearest-neighbour K, γ_2/γ_1 = 4cos²36° ≈ 2.62 for any nonzero hopping probability. "In a spin-1 law, the cos 2φ part falls with nearly four times the exponent" is therefore wrong there.
- The §8 figure σ ≲ 8.5×10⁻³ rad inherits this. It holds only if all weight lies at small offsets, which needs M ≳ 2π/σ ≈ 740 for even one grid step of that size. Below that M, σ is a rare-jump rms and the conversion factor depends on M and shape. For M = 5, γ_1 differs from σ²/2 by about 12%. With far jumps the factor is larger.

**Error 3: expectations used as single-history bounds (§8 and Result 2).**
- The heading "Single histories follow this law" does not follow from the variance bound alone. The bound says A_k/a_k stays within about √[2v/(M t0(1−2γ))] of A_k(t0). For v = 1, M = 5, t0 = 1 and γ ≈ 0, that is 0.63, comparable to the signal. It is informative only when M t0 A_k(t0)² ≫ 2v. This condition is missing.
- §8 infers γ_1 ≲ δ/ln F from one observed stable contrast. This needs the reinforced-copying wander to be ≪ δ, i.e. M t0 V² ≳ 2/δ². For δ = 10⁻³ that is about 2×10⁶ records already present at the start of the window. Otherwise stability could result from upward wander cancelling the decay. No such condition is stated.
- "The sensitive test is a class with small known t0" omits this noise. With γ_1 = 3.6×10⁻⁵ and ln F = 27.6 the signal is 10⁻³. A window starting at small t0 has fractional noise of order (M t0)^{-1/2} ≫ 10⁻³, and the same noise enters the proposed two-slope comparison. A usable test must start the window at T_1 with M T_1 ≳ 2/(Vγ ln F)² and run to t ≫ T_1. The sensitivity claim is not derived.

**Hypothesis use and triviality**
- The shared-precedent kernel K is an addition, and it is declared. Fading results from this added kernel combined with the hypothesis. Under exact similarity the effect vanishes, so this is a conditional model study.
- It is not a bare restatement of the hypothesis, since the recursion and the harmonic inequality have content. The mathematics is a standard linear reinforced process. "Call it a derivation" is respected.

**Consistency with existing bounds**
- No conflict with data is shown or needed, but the illustrative bound is affected by Errors 2 and 3.

**Literature search**
- Queries covered: Smolin precedence with inexact similarity, kernel or contrast decay; testable or simulated models of precedence; and interacting reinforced urns with circulant or eigenvalue decay rates. I read search results and the abstract page of 1205.3707, not the full papers.
- I did not find ring-kernel precedent with power-law contrast fading or the γ_2 ≤ 4γ_1 locking. NOT FOUND applies to that application only. This was a limited search.
- Closest prior work:
  - Smolin, hypothesis source: https://arxiv.org/abs/1205.3707
  - Smolin, Temporal naturalism (novel states as a test): https://arxiv.org/pdf/1310.8539
  - Smolin and Verde, The quantum mechanics of the present: https://arxiv.org/pdf/2104.09945
  - Dai Pra, Louis, Minelli, synchronization via interacting reinforcement (power-law L² synchronization of Pólya urns): https://projecteuclid.org/euclid.jap/1402578643
  - Synchronization of reinforced stochastic processes with a network-based interaction (closest mathematics): https://arxiv.org/pdf/1607.08514
  - Networks of reinforced stochastic processes, whose summary cites synchronization rates and variances governed by the interaction-matrix eigenstructure: https://arxiv.org/pdf/2206.07514
  - Interacting urns on a finite directed graph: https://arxiv.org/pdf/1905.10738

**Repair**
- Replace the "require exact similarity" claim with the condition on γ_k.
- Define narrow as Δ → 0 with M ≫ 2π/Δ.
- State M t0 A_k(t0)² ≫ 2v and an explicit signal-to-noise condition in Result 2 and §8.
