# Information loss forces every exact decoder of the radiation to be unphysical

- Hypothesis: #43 Black holes really destroy information ([file](../../hypotheses/043-black-holes-really-destroy-information.md), [Lean](../../formal/H043.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [043-information-loss-forces-every-exact-decoder-of-the-radiation-try3.lean](043-information-loss-forces-every-exact-decoder-of-the-radiation-try3.lean)

## Result
Suppose some normalised pure infalling state evaporates into mixed radiation. Then no positivity-preserving operation can exactly undo the evaporation. If a linear map R gives R(evap ρ) = ρ for every ρ, then R sends some valid density matrix to a matrix that is not positive semidefinite. That output would assign negative probabilities.

This is a separate statement from "evolution is not unitary". Information loss does not by itself make evap non-invertible. For example, the partially depolarising map ρ ↦ (1-p)ρ + p Tr(ρ) I/2 with 0 < p < 1 has a linear inverse. The theorem says that any such inverse must fail positivity, even though complete positivity is not required. So exact reconstruction of the infalling matter is possible only through a non-physical operation.

## How it follows from the hypothesis
1. Suppose R is a linear left inverse of evap and R preserves positivity. In finite dimensions an injective linear map is surjective, so R is also a right inverse: evap(R X) = X for all X.
2. Let ψ be the normalised state from the hypothesis, with P = |ψ⟩⟨ψ| and σ = evap(P). Then σ is positive semidefinite, Tr σ = 1, R σ = P, and Tr σ² < 1.
3. Since Tr σ = 1, some diagonal entry a = σ_ii is nonzero. Positivity makes a real and a > 0.
4. Cauchy-Schwarz holds for the semi-inner product x†σy. It is proved here from the discriminant of a nonnegative real quadratic. Let u = σ e_i. Then |u†y|² ≤ a · y†σy, so both A = |u⟩⟨u| and aσ - A are positive semidefinite.
5. R maps both A and aσ - A to positive semidefinite matrices, and these two images add up to aR(σ) = aP.
6. Rank-one lemma: if M and N are positive semidefinite, M + N = kP, and P = |ψ⟩⟨ψ| with |ψ| = 1, then M = cP for some c. For y ⊥ ψ we get y†My = 0, and Cauchy-Schwarz then gives My = 0. So every column of M is a multiple of Mψ, and Hermiticity forces M = cP.
7. So R(A) = cP. Applying evap gives |u⟩⟨u| = A = evap(R A) = cσ.
8. Taking traces gives c = u†u, and c ≠ 0 because u_i = σ_ii ≠ 0. Then Tr(A²) = c² and Tr((cσ)²) = c² Tr σ², so Tr σ² = 1. This contradicts step 2.

## Why the hypothesis is needed
In `unitaryWorld`, evaporation is the identity. The identity is an exact left inverse and preserves positivity, so Result fails there (`needs`). The hypothesis supplies the pure state whose image σ is mixed. The inequality Tr σ² < 1 is exactly what steps 3 to 8 contradict.

```lean
open Matrix
open scoped ComplexOrder

/-- Any linear map that exactly recovers every infalling density matrix from the
final radiation must send some physical (positive semidefinite) state to a
non-positive matrix. -/
def Result (w : World) : Prop :=
  ∀ R : Matrix (Fin w.n) (Fin w.n) ℂ →ₗ[ℂ] Matrix (Fin w.n) (Fin w.n) ℂ,
    (∀ ρ, R (w.evap ρ) = ρ) →
      ∃ ρ : Matrix (Fin w.n) (Fin w.n) ℂ, ρ.PosSemidef ∧ ¬ (R ρ).PosSemidef
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: **Match.** The English matches Result. If R is a linear map with R(evap ρ) = ρ for every ρ, then R sends some positive semidefinite matrix to one that is not. The English does not claim complete positivity. The extra remark about partial depolarisation having a non-positive linear inverse is correct context and adds nothing to the claim. The English states it as an implication from Hypothesis, which is the Hypothesis → Result that Lean checked.

**From the wild part.** It does not rest on the wild part. Result is the contrapositive of a standard fact. A positive, trace-preserving linear map in finite dimensions whose inverse is also positive must be ρ ↦ UρU† or ρ ↦ Uρᵀ U† (a Kadison/Wigner-type characterisation of order automorphisms). Such a map sends pure states to pure states. The hypothesis says only that evap sends some pure state to a mixed one, so evap is not one of these forms, and any inverse fails positivity.

That is known mathematics applied to the modelling assumptions (linear, trace-preserving, positive). The "black holes destroy information" content is used only as "this channel is not a unitary or antiunitary conjugation". The physics adds nothing. The theorem says the same thing about any noisy channel, such as a depolarising qubit or a lossy fibre. The hand-made Cauchy–Schwarz and rank-one argument just reproves this standard fact in the special case where a positive left inverse is assumed. The physics phrase "exact recovery of infallen matter needs an unphysical decoder" is also a familiar point: only unitary channels have physical inverses, which is the basis of "information is lost unless evolution is unitary".

**Novelty.** I ran one search: "positive trace-preserving map whose inverse is positive is unitary or antiunitary conjugation".
- arXiv:1602.04968 (https://arxiv.org/pdf/1602.04968): states that a positive trace-preserving map has a positive inverse exactly when it is X ↦ MXM⁻¹ or X ↦ MXᵀM⁻¹, and preserving orthogonality forces M to be unitary. I only saw the search snippet, not the full paper.
- arXiv:1302.3356 (https://arxiv.org/pdf/1302.3356): shows that positive, trace-preserving automorphisms are Φ(T) = UTU* with U unitary or antiunitary.
- arXiv:2103.12552 (https://arxiv.org/pdf/2103.12552v1): restates Wigner's unitary–antiunitary theorem.
- Also related: "Maps and inverse maps in open quantum dynamics" (https://arxiv.org/pdf/0710.4554) and the Nayak–Sen result that a channel has a CPTP inverse only if it is unitary.

**Verdict: don't keep it.** It is a correct special case of a known theorem, and the black-hole framing is decorative.
