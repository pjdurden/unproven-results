# Everpresent Λ is quantized, in steps of order ρ_M / t²

- Hypothesis: #60 The cosmological constant fluctuates ([file](../../hypotheses/060-the-cosmological-constant-fluctuates.md), [Lean](../../formal/H060.lean))
- Date: 2026-12-01
- Status: REJECTED
- Lean: [060-everpresent-is-quantized-in-steps-of-order-m-t-try3.lean](060-everpresent-is-quantized-in-steps-of-order-m-t-try3.lean)

## Result
Take any world that satisfies the hypothesis. Then there is one fixed offset c, a step size δ_k > 0 at each epoch, and one constant C > 0 with two properties:

1. **Ladder.** Almost surely, at every epoch k, the dark-energy density lies on the evenly spaced ladder c + n·δ_k for some integer n.
2. **Step size.** At every epoch, (δ_k t_k²)² ≤ C ρ_M,k² and ρ_M,k² ≤ C (δ_k t_k²)².

So δ_k equals ρ_M,k / t_k² up to a fixed constant factor. Since ρ_M ~ t⁻², the step size is δ_k ~ t⁻⁴ in Planck units.

In words: the dark energy can only take values on a discrete ladder. The spacing at each epoch is the matter density times 1/t², up to a fixed constant. That makes the spacing a fraction of about t⁻² of the matter density, which is around 10⁻¹²⁰ today. Λ looks continuous only because each step is so small compared with ρ_M.

## How it follows from the hypothesis
1. **Lattice (lemma `lattice_step`).** Clause (1) says that almost surely ρ_Λ,k = α(N_k − V_k)/V_k, where N_k is a whole number of atoms. This rewrites as ρ_Λ,k = −α + n·(|α|/V_k), with n = N_k if α ≥ 0 and n = −N_k if α < 0. So the offset is c = −α, the same at every epoch, and the step is δ_k = |α|/V_k > 0.
2. **Step size in terms of α and V.** (δ_k t_k²)² = (α²/V_k)·(t_k⁴/V_k).
3. **Clause (2).** This bounds the first factor: ρ_M²/100 ≤ α²/V_k ≤ 100 ρ_M².
4. **FRW scaling.** From a ≤ V_k/t_k⁴ ≤ A it follows that 1/A ≤ t_k⁴/V_k ≤ 1/a.
5. **Combine.** Multiplying the bounds gives ρ_M²/(100A) ≤ (δ_k t_k²)² ≤ 100ρ_M²/a. So C = 100/a + 100A works at every epoch.
6. **Almost-sure ladder.** Passing the almost-sure identity of clause (1) through step 1 gives the ladder at every epoch.

## Why the hypothesis is needed
- **What each clause does.** Clause (1) supplies the integer N_k, which is what makes the dark energy discrete, and it fixes one offset −α for all epochs. Clause (2), together with the FRW scaling, ties the step size to ρ_M/t². Without clause (2), α could be anything and the step size would have no link to the matter density.
- **A world where the result fails (`needs`).** Keep the same cosmology and the same Poisson sprinkling. Let the dark energy be 0, 1 or √2 depending on whether the first shell holds 0 atoms, 1 atom, or more. Each case has positive probability, so all three values would have to sit on one ladder c + ℤδ₀. Then 1 = qδ₀ and √2 = pδ₀ for integers p and q, which makes √2 = p/q. That is impossible because √2 is irrational, so this world has no ladder.

```lean
open MeasureTheory

/-- Everpresent-Λ quantization: one offset `c`, step sizes `δ k` with `δ k * t k ^ 2`
comparable to `rhoM k` (squared form, constant `C`), and almost surely the dark energy at
each epoch lies on the ladder `c + n * δ k`, `n : ℤ`. -/
def Result (w : World) : Prop :=
  ∃ c : ℝ, ∃ δ : ℕ → ℝ, ∃ C : ℝ, 0 < C ∧
    (∀ k, 0 < δ k ∧
      (δ k * w.t k ^ 2) ^ 2 ≤ C * w.rhoM k ^ 2 ∧
      w.rhoM k ^ 2 ≤ C * (δ k * w.t k ^ 2) ^ 2) ∧
    ∀ k, ∀ᵐ ω ∂w.P, ∃ n : ℤ, w.rhoL k ω = c + (n : ℝ) * δ k
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:

**Match.** The English describes the formal Result correctly: one offset c fixed for all epochs, a step δ_k > 0, and the two-sided bound that makes δ_k·t_k² comparable to ρ_M,k. Three statements in the English are not in Result:
- the "~10⁻¹²⁰ today" figure,
- δ_k ~ t⁻⁴,
- "Λ looks continuous only because each step is so small."

The first two follow from the World's FRW scaling, so they are fair but extra. The third is a physical reading, not something Result says. None of these goes beyond the formal claim in a way that would change it, so this is a weak YES.

**From the wild part: no.** This is not worth keeping.
- **The ladder is just clause (1) restated.** Clause (1) writes ρ_Λ as α(N−V)/V with N a whole number. Any function of the form α(N−V)/V with N an integer sits on the ladder −α + ℤ·|α|/V, because a count of atoms is a whole number. The "wild" content, that dark energy is Poisson noise in spacetime atoms, adds nothing beyond "a whole-number count appears in a fixed affine formula." Clause (3), the sign changes, is never used.
- **The step size is a few lines of algebra.** δ = |α|/V = (|α|/√V)·(1/√V). Clause (2) puts the first factor at about ρ_M, and the FRW assumption V ~ t⁴ puts the second at t⁻². That is a modelling assumption plus a short calculation, with no physics input from the hypothesis.
- **The physics doesn't hold up.** "Quantized Λ" is an artifact of the Lean model making ρ_Λ an exact affine function of N. In the actual Ahmed–Dodelson–Greene–Sorkin model, Λ follows a stochastic evolution driven by accumulated fluctuations (ΔΛ ~ 1/√V). It is not exactly α(N−V)/V, so this ladder would not survive. The ladder's own numbers also make it look artificial:
  - The offset c = −α is about Planck density: α ~ ρ_M·√V ~ 1 in Planck units.
  - The observed ρ_Λ sits at a level n ~ V ~ 10²⁴⁰ on that ladder.
  - The step is ~10⁻²⁴⁰ in Planck units, so the discreteness can never be observed.
- **The counterexample (`needs`) is decorative.** It only shows that an arbitrary ρ_Λ need not lie on a ladder. It says nothing about the hypothesis doing real work.

**Novelty.** I ran one search: "everpresent Lambda causal set discrete number of elements N cosmological constant quantized steps 1/V". I found no paper that states "Λ is quantized in steps of ρ_M/t²" as a result. The literature presents Λ as continuous stochastic fluctuations from Poisson noise in N, with ΔΛ ~ 1/√V. The ladder is implicit in N being a whole number and is too trivial for anyone to state, so "not found" reflects triviality, not a new finding.

Sources:
- [Everpresent Λ (Ahmed, Dodelson, Greene, Sorkin), astro-ph/0209274](https://arxiv.org/abs/astro-ph/0209274)
- [ar5iv version](https://ar5iv.labs.arxiv.org/html/astro-ph/0209274)
- [Aspects of Everpresent Λ (I), arXiv:2304.03819](https://arxiv.org/abs/2304.03819v2)
- [arXiv:0710.1675](https://www.arxiv.org/pdf/0710.1675)
- [Causal Sets review, arXiv:1001.4041](https://arxiv.org/pdf/1001.4041)
