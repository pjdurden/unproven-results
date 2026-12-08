# A pure dipole in α rules out a pure monopole-plus-dipole elementary charge

- Hypothesis: #31 Constants of nature vary across space ([file](../../hypotheses/031-constants-of-nature-vary-across-space.md), [Lean](../../formal/H031.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [031-a-pure-dipole-in-rules-out-a-pure-monopole-plus-dipole-eleme-try2.lean](031-a-pure-dipole-in-rules-out-a-pure-monopole-plus-dipole-eleme-try2.lean)

## Result
Suppose the fine-structure constant follows a true dipole across the sky, α(n) = α₀(1 + A n·d) with A ≠ 0. Then α is exactly a monopole plus a dipole. The elementary charge it implies, e(n) = √(4π ε₀ ħ c α(n)), is **not**. There is no constant e₀ and no vector D (of any length, zero included) with e(n) = e₀ + n·D in every direction. So a sky map of e must carry quadrupole and higher multipoles, and it cannot be constant.

This means the dipole claim depends on which coupling it is stated for. At most one of α and e can be a pure dipole. A pure-dipole fit cannot describe both, so the two parameterisations make different predictions for the higher multipoles.

## How it follows from the hypothesis
1. **α is a monopole plus a dipole.** α(n) = α₀ + n·(α₀A d).
2. **Squared charge.** For unit n, e(n)² = K α(n) with K = 4π ε₀ ħ c > 0. This holds because the square root of a positive number squares back to that number.
3. **Suppose e is a monopole plus a dipole**, e(n) = e₀ + n·D. Squaring and using the hypothesis gives (e₀ + n·D)² = K α₀ (1 + A n·d) for every unit n.
4. **Antipodal sum.** Apply step 3 at n and at −n (also a unit vector) and add. The terms linear in n cancel, leaving (n·D)² = K α₀ − e₀² =: c for every unit n. So the squared projection of D is the same in every direction.
5. **Three test directions.** Use x̂, ŷ and the unit vector (3/5, 4/5, 0). This gives D₀² = c, D₁² = c and (3D₀/5 + 4D₁/5)² = c. Expanding the third and using the first two gives D₀D₁ = 0. Then c² = D₀²D₁² = 0, so c = 0.
6. **The axis sees no dipole in e.** Step 4 at n = d gives (d·D)² = c = 0, so d·D = 0.
7. **Contradiction.** Step 3 at d and at −d now reads e₀² = Kα₀(1 + A) and e₀² = Kα₀(1 − A). Subtracting gives K α₀ A = 0. That is impossible, because K > 0, α₀ > 0 and A ≠ 0.

## Why the hypothesis is needed
Take a world where α is the same in every direction. Then e is constant, which is a monopole plus a zero dipole, so the Result fails there (`needs`). The argument depends on A ≠ 0: that is the only thing that produces the contradiction in step 7. It also depends on the exact form "constant plus a term linear in n·d", which is used in steps 1, 3 and 4. A general anisotropic α would not support either step.

```lean
/-- `f` is a monopole plus a dipole on the celestial sphere: on unit directions it
equals a constant plus a linear function of the direction (the dipole may be zero). -/
def MonoDipole (f : (Fin 3 → ℝ) → ℝ) : Prop :=
  ∃ c0 : ℝ, ∃ D : Fin 3 → ℝ, ∀ n : Fin 3 → ℝ, IsUnit3 n → f n = c0 + dot n D

/-- Result: α is a monopole plus a dipole, but the implied elementary charge is not
(so it carries higher multipoles and in particular is not constant). -/
def Result (w : World) : Prop :=
  MonoDipole w.alpha ∧ ¬ MonoDipole w.charge
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The formal Result is narrow: MonoDipole(α) ∧ ¬MonoDipole(e), restricted to unit directions. The English claims more than that:
  - "At most one of α and e can be a pure dipole" is a two-way claim. Result only proves one direction (α is a dipole ⇒ e is not monopole+dipole).
  - "The two parameterisations make different predictions" and "the dipole claim depends on which coupling it is stated for" are interpretation. Lean does not state them.
  - "Must carry quadrupole and higher multipoles" is only informally implied by ¬MonoDipole. No multipole expansion is formalised.
  - The core sentence does match, but the extra claims fail the "no more" test.
- **From the wild part.** The proof uses A ≠ 0 only to say that α is a non-constant affine function of n. The rest is basic mathematics: the square root of a non-constant affine function on S² is not affine. That would be true of any positive quantity with a dipole, so it has nothing to do with α, the equivalence principle or varying constants. The modelling choice (fixed ε₀, ħ, c, so e ∝ √α) does all the physics. Choose different constants to vary and the "result" changes, so it is a statement about the parameterisation, not about nature.
- **Physically empty.** Webb et al. report A ~ 10⁻⁵. Expanding √(1 + A cos θ) gives a quadrupole of order A²/8 ~ 10⁻¹¹, far below any measurement precision. The two parameterisations are indistinguishable to first order (Δα/α = 2Δe/e), which is why the literature treats them as equivalent. The "different predictions for higher multipoles" can't be observed.
- **Novelty.** This is standard first-year Taylor expansion combined with α = e²/(4πε₀ħc). The search found no paper stating the √-quadrupole point as a result, and none would be worth writing. The dipole fits use Δα/α = A cos Ψ directly, and the varying-e and varying-α frameworks are known to be equivalent at linear order. Sources checked: [King et al. 2012, arXiv:1202.4758](https://arxiv.org/abs/1202.4758); [Pinho & Martins 2016, arXiv:1603.04498](https://arxiv.org/abs/1603.04498); [Martins review, arXiv:1709.02923](https://arxiv.org/pdf/1709.02923); [Shaw 2005, hep-th/0509093](https://arxiv.org/pdf/hep-th/0509093); [Challenges for ΛCDM, arXiv:2105.05208](https://arxiv.org/pdf/2105.05208); [α review, arXiv:2506.18328](https://arxiv.org/pdf/2506.18328).
- **Verdict:** discard. It is a trivial non-linearity artifact and is unobservable at the claimed amplitude.
