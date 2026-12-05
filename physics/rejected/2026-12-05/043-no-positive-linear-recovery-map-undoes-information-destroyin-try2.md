# No positive linear recovery map undoes information-destroying evaporation

- Hypothesis: #43 Black holes really destroy information ([file](../../hypotheses/043-black-holes-really-destroy-information.md), [Lean](../../formal/H043.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [043-no-positive-linear-recovery-map-undoes-information-destroyin-try2.lean](043-no-positive-linear-recovery-map-undoes-information-destroyin-try2.lean)

## Result

Take any world in which evaporation sends some normalised pure state to a mixed state. In that world, no recovery map R undoes evaporation. Here R can be any linear map on the radiation's operators that sends positive semidefinite matrices to positive semidefinite ones. R does not need to be completely positive or trace preserving. For every such R there is some operator ρ with R(evap ρ) ≠ ρ.

This rules out every quantum channel as a decoder, and also every positive map that is not completely positive. It is not just a claim about unitary or antiunitary decodings. The proof uses all three modelling axioms: linearity, trace preservation and positivity preservation.

## How it follows from the hypothesis

1. Suppose a positive linear map R satisfies R ∘ evap = id. Then evap is injective. Matrices of a fixed size form a finite-dimensional space, so evap is also surjective.
2. Let ψ be the normalised state given by the hypothesis, P = |ψ⟩⟨ψ| and M = evap(P). M is positive semidefinite because evap preserves positivity, and its trace is 1 because evap preserves trace. So some diagonal entry s = M_ii is nonzero. It is real because M is Hermitian.
3. Let E be the projector onto basis vector i, so that E X E = X_ii E for every X. Set K = s⁻¹ E M and T = s⁻¹ M E M. Matrix algebra gives K†MK = T, K†M = T and MK = T. So T = K†MK and M − T = (1−K)† M (1−K), and both are positive semidefinite.
4. **Pure states are extremal** (lemma `extremal`). Suppose X + Y = P with X and Y positive semidefinite. Take any v ⊥ ψ. The two quadratic forms at v are nonnegative and add to 0, so Xv = 0. Since X is Hermitian, X = cP.
5. R(T) + R(M − T) = R(M) = P, and both terms are positive semidefinite, so R(T) = cP. By surjectivity, T = evap(A) for some A. Then A = R(T) = cP, and so T = cM.
6. From step 3, E T E = s E, so T_ii = s. Also T_ii = c s, and s ≠ 0, so c = 1. Hence M = s⁻¹ M E M, which means M has rank one.
7. Then M² = s⁻¹ (M²)_ii M. Using trace cyclicity and E² = E, tr M = s⁻¹ tr(MEM) = s⁻¹ (M²)_ii. Since tr M = 1, this gives M² = M.
8. So Tr(M²) = Tr M = 1, and M is pure. This contradicts the hypothesis that its purity is below 1.

## Why the hypothesis is needed

In `unitaryWorld`, evap is the identity. The identity is a positive linear map that recovers every operator exactly, so `Result` fails there (`needs`). The contradiction in the proof comes from the extremality of pure states (steps 4 to 6). That argument only gets started when the image of a pure state is not pure, which is exactly what the hypothesis provides.

```lean
open Matrix
open scoped ComplexOrder

/-- Irreversibility of evaporation: no recovery operation on the radiation that is
linear and maps positive semidefinite operators to positive semidefinite operators
(a much weaker requirement than being a quantum channel) undoes the evaporation map. -/
def Result (w : World) : Prop :=
  ∀ R : Matrix (Fin w.n) (Fin w.n) ℂ →ₗ[ℂ] Matrix (Fin w.n) (Fin w.n) ℂ,
    (∀ ρ : Matrix (Fin w.n) (Fin w.n) ℂ, ρ.PosSemidef → (R ρ).PosSemidef) →
    ∃ ρ : Matrix (Fin w.n) (Fin w.n) ℂ, R (w.evap ρ) ≠ ρ
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English says that for every linear map R preserving positive semidefiniteness there is some operator ρ with R(evap ρ) ≠ ρ. That is exactly what `Result` says. It does not require R to be completely positive or trace preserving, and ρ ranges over all operators, not just states. The English also says the proof uses all three axioms. That is commentary about the proof, not part of the claim, so it doesn't count against the match.
- **The result doesn't rest on the wild part.** `Result` says that a non-unitary evaporation map has no positive left inverse. This is the contrapositive of a standard fact. If a positive linear map on a finite matrix algebra has a positive inverse, it is an automorphism of the positive semidefinite cone. Such a map sends extreme rays (rank-one matrices) to extreme rays. Adding trace preservation, it sends pure states to pure states, and Wigner/Kadison-type theorems then make it a unitary or antiunitary conjugation, X ↦ UXU* or UXᵀU*. Steps 4–7 of the proof just re-derive "extreme rays go to extreme rays" by hand.
  - The hypothesis only supplies a pure state whose image is mixed. Nothing about black holes, evaporation or semiclassical physics is used. Any noisy channel on a qubit, such as `depol`, satisfies the same statement.
  - So the result is the hypothesis restated ("non-unitary means irreversible") plus known structure theory of positive maps. It is not a consequence of anything wild. Physically it is folklore: Hawking's "superscattering has no inverse" argument, and Nielsen–Chuang's "a channel is reversible iff it is unitary." The only part that goes beyond the textbook version is allowing a positive but not completely positive decoder. Choi–Hadwin–Nordgren–Radjavi–Rosenthal (positive maps with positive inverses) and Schneider's 1965 classification of cone automorphisms already cover that.
  - **Verdict:** not worth keeping.
- **Novelty.** One web search ("positive linear map with positive inverse … pure states … order automorphism PSD cone"):
  - Molnár, order automorphisms of observables: these are unitary or antiunitary implemented. https://arxiv.org/abs/math/0108058
  - Šemrl, order- and spectrum-preserving maps on positive operators. It cites Choi–Hadwin–Nordgren–Radjavi–Rosenthal on positive maps with positive inverses. https://www.cambridge.org/core/services/aop-cambridge-core/content/view/2791F077F81C5411CF45F7F5A39A0E72/S0008414X00015285a.pdf/order-and-spectrum-preserving-maps-on-positive-operators.pdf
  - GPT reconstruction: normalised order isomorphisms send pure states to pure states. https://arxiv.org/abs/2306.00362
  - Hypothesis source: https://arxiv.org/abs/1703.02140

Sources:
- [Molnár, Order automorphisms of the set of bounded observables](https://arxiv.org/pdf/math/0108058)
- [Šemrl, Order and spectrum preserving maps on positive operators](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/2791F077F81C5411CF45F7F5A39A0E72/S0008414X00015285a.pdf/order-and-spectrum-preserving-maps-on-positive-operators.pdf)
- [Self-duality and Jordan structure of quantum theory (arXiv 2306.00362)](https://arxiv.org/pdf/2306.00362)
