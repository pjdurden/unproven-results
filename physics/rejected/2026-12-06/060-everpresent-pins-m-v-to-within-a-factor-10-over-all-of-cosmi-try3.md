# Everpresent Λ pins ρ_M²V to within a factor 10⁴ over all of cosmic history and gives the dark energy a permanent one-sided floor

- Hypothesis: #60 The cosmological constant fluctuates ([file](../../hypotheses/060-the-cosmological-constant-fluctuates.md), [Lean](../../formal/H060.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [060-everpresent-pins-m-v-to-within-a-factor-10-over-all-of-cosmi-try3.lean](060-everpresent-pins-m-v-to-within-a-factor-10-over-all-of-cosmi-try3.lean)

## Result
For every World satisfying the hypothesis:

(a) **Matter density is tied to causal-past volume.** For all epochs j and k,
ρ_M(k)² V(k) ≤ 10⁴ · ρ_M(j)² V(j).
So ρ_M stays within a factor 100 of C/√V for one constant C, over the whole history. FRW scaling alone (ρ_M ~ t⁻², V ~ t⁴) only pins this up to an arbitrary constant factor.

(b) **The dark energy has a permanent one-sided floor.** There is a sign σ = ±1 such that, at every epoch k, almost surely
σ · ρ_Λ(k) ≥ −10 ρ_M(0) √V(0).
In one direction the dark energy can never go past a fixed constant set at the first epoch. This holds even though the hypothesis has it flipping sign over and over.

## How it follows from the hypothesis
1. Clause (2), upper half: α²/V(k) ≤ 100 ρ_M(k)². Multiply through by V(k) > 0 to get α² ≤ 100 ρ_M(k)² V(k) (`e2`).
2. Clause (2), lower half: ρ_M(k)²/100 ≤ α²/V(k). This gives ρ_M(k)² V(k) ≤ 100 α² (`e1`).
3. Chain steps 2 and 1 through the single fixed coupling α: ρ_M(k)²V(k) ≤ 100α² ≤ 10⁴ ρ_M(j)²V(j). That is part (a).
4. Set B = 10 ρ_M(0)√V(0) ≥ 0. Then B² = 100 ρ_M(0)² V(0) ≥ α² (step 1 at k = 0). A short lemma (`wild_abs_le`) turns this into |α| ≤ B.
5. Discreteness: the atom count N = cnt k ω is a natural number, so N ≥ 0 and (N − V)/V ≥ −1 (`hq`).
6. α ≠ 0, so either α > 0 or α < 0. Take σ = sign α. By clause (1), almost surely ρ_Λ = α(N − V)/V. Then σρ_Λ = |α|(N − V)/V ≥ −|α| ≥ −B. That is part (b).

## Why the hypothesis is needed
The world W2 uses the same sprinkling, times and volumes as the satisfying world, but its matter density is 1000 times larger at epoch 0 only. It still meets FRW scaling (with a = 1, A = 1000). There ρ_M²V equals 10⁶ at epoch 0 and 1 at epoch 1, so (a) fails. No ordinary cosmology forces ρ_M√V to be constant within a factor 100. What forces it is the requirement that one fixed coupling makes the Poisson noise α/√V track ρ_M at every epoch. Part (b) needs clause (1) plus the fact that atoms come in nonnegative whole numbers: a fluctuation can't drop below zero atoms.

```lean
open MeasureTheory

/-- (a) `rhoM^2 * V` is a cosmic invariant up to a factor `10^4`;
(b) the dark energy has a permanent one-sided floor fixed by the first epoch. -/
def Result (w : World) : Prop :=
  (∀ j k : ℕ, w.rhoM k ^ 2 * w.V k ≤ 10000 * (w.rhoM j ^ 2 * w.V j)) ∧
  (∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ k, ∀ᵐ ω ∂w.P,
      -(10 * w.rhoM 0 * Real.sqrt (w.V 0)) ≤ σ * w.rhoL k ω)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English matches the Lean `Result`. Part (a) says ρ_M(k)²V(k) ≤ 10⁴·ρ_M(j)²V(j) for all j, k. Part (b) says there is a sign σ = ±1 with σρ_Λ(k) ≥ −10ρ_M(0)√V(0) almost surely at every epoch. The extra lines ("FRW only pins up to arbitrary constant", "even though it flips sign") are commentary, not added claims.
- **Not from the wild part. Part (a)** is clause (2) rearranged. Clause (2) says α²/V ≈ ρ_M² within a factor 100, which is the same as ρ_M²V ≈ α². Chaining two such inequalities through α gives the factor 10⁴. This is the defining Everpresent-Λ scaling, ρ_Λ ~ V^(−1/2) ~ ρ_M ~ H². The Poisson noise, the sign changes and the causal-set structure play no role. The comparison world W2 only shows that clause (2) is an extra assumption beyond FRW scaling. It does not make the consequence deep.
- **Not from the wild part. Part (b)** follows from N ∈ ℕ, so (N−V)/V ≥ −1. Clause (2) at k = 0 then bounds |α| by 10ρ_M(0)√V(0). That is a trivial lower bound on a nonnegative count. It also says almost nothing physically. The floor is about |α|, a constant, while the typical size of ρ_Λ is |α|/√V(k), which goes to 0. At late epochs the floor sits about √V(k) standard deviations away, so the "permanent one-sided floor" never comes into play.
- **Why this is decorative.** The result also depends on how the model was formalized: ρ_Λ = α·(N−V)/V with a single fixed α. In Ahmed–Dodelson–Greene–Sorkin, Λ is driven by the fluctuation δN ~ √V, so the scaling is Λ ~ 1/√V. The floor ρ_Λ ≥ −|α| comes from the toy normalization, not from that physics. Overall the hypothesis is used as algebra on clause (2) plus N ≥ 0.
- **Novelty.** Λ ~ V^(−1/2) ~ H², meaning ρ_Λ tracks ρ_M at every epoch, is the standard "everpresent Λ" prediction (Sorkin 1987; Ahmed et al. 2002). I found nothing stating the floor bound, but it is a trivial corollary of counts being nonnegative and not a new result. Searched: "everpresent Lambda causal set rho_Lambda ~ V^{-1/2} ~ H^2 Sorkin fluctuation N - V".
- **Sources:**
  - [Everpresent Λ (astro-ph/0209274)](https://arxiv.org/abs/astro-ph/0209274)
  - [Causal set review 1903.11544](https://arxiv.org/pdf/1903.11544)
  - [Out of Nowhere 2009.02951](https://arxiv.org/pdf/2009.02951)
  - [A Strong Constraint on Ever-Present Lambda (gr-qc/0612128)](https://arxiv.org/pdf/gr-qc/0612128)
  - [Zwane–Afshordi–Sorkin 1703.06265](https://ar5iv.arxiv.org/html/1703.06265)
  - [Das et al. 2304.03819](https://arxiv.org/html/2304.03819v2)
  - [0710.1675](https://www.arxiv.org/pdf/0710.1675)
- **Verdict:** not worth keeping.
