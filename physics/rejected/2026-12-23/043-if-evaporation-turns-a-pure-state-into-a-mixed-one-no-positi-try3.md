# If evaporation turns a pure state into a mixed one, no positive map can reverse it

- Hypothesis: #43 Black holes really destroy information ([file](../../hypotheses/043-black-holes-really-destroy-information.md), [Lean](../../formal/H043.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [043-if-evaporation-turns-a-pure-state-into-a-mixed-one-no-positi-try3.lean](043-if-evaporation-turns-a-pure-state-into-a-mixed-one-no-positi-try3.lean)

## Result
Suppose evaporation sends some normalised pure state to a mixed state. Then no linear map R that sends positive semidefinite matrices to positive semidefinite matrices can satisfy R(evap ρ) = ρ for every ρ.

R does not have to preserve trace or be completely positive. A linear inverse of evap can still exist. Partial depolarisation ρ ↦ (1-p)ρ + p Tr(ρ) I/n with p < 1 is an example. The point is that any such inverse sends some physical state to an unphysical one. So no physical operation can rebuild the past from the radiation.

## How it follows from the hypothesis
1. Suppose R undoes evap. Then evap is injective. A linear map from a finite-dimensional space to itself is then bijective. So R is the two-sided inverse of evap, and R is injective too.
2. Let P = |ψ⟩⟨ψ| be the pure state from the hypothesis and let σ = evap(P). Then:
   - σ is positive semidefinite,
   - Tr σ = 1,
   - R(σ) = P,
   - Tr σ² < 1.
3. Since σ ≠ 0, pick v with σv ≠ 0. Then β = ⟨v,σv⟩ is a strictly positive real number, because ⟨v,σv⟩ = 0 would force σv = 0.
4. Cauchy–Schwarz for the form given by σ shows that βσ − |σv⟩⟨σv| is positive semidefinite. The proof checks ⟨y,σy⟩ ≥ 0 at y = βx − ⟨v,σx⟩v. So βσ splits into two positive pieces, a = |σv⟩⟨σv| and B = βσ − a.
5. R is positive, so R(a) and R(B) are positive semidefinite, and they add up to βP. A pure state cannot be split in a non-trivial way: if two positive matrices add up to a multiple of |ψ⟩⟨ψ|, each one is a multiple of |ψ⟩⟨ψ|. The proof shows that each piece kills ψ^⊥ and has ψ as an eigenvector. So R(a) = cP = R(cσ).
6. R is injective, so a = cσ. Taking traces gives c = ‖σv‖², which is not zero.
7. Since a² = ‖σv‖² a, it follows that σ² = σ. Then Tr σ² = Tr σ = 1, which contradicts step 2.

## Why the hypothesis is needed
In `unitaryWorld` the evolution is the identity. R = id is a positive linear map that undoes it, so the Result fails there.

The Result is not equivalent to the Hypothesis. The map ρ ↦ Tr(ρ)|0⟩⟨0| sends every pure state to a pure state, yet nothing can reverse it. What the proof uses is exactly the step from pure to mixed. A mixed σ splits into positive pieces that are not multiples of each other. Its required image P cannot be split that way.

```lean
open Matrix
open scoped ComplexOrder

/-- A physical recovery map: linear, positivity preserving, and undoing
evaporation on every input. Trace preservation is not required. -/
def IsRecovery (w : World)
    (R : Matrix (Fin w.n) (Fin w.n) ℂ →ₗ[ℂ] Matrix (Fin w.n) (Fin w.n) ℂ) : Prop :=
  (∀ X : Matrix (Fin w.n) (Fin w.n) ℂ, X.PosSemidef → (R X).PosSemidef) ∧
    ∀ ρ, R (w.evap ρ) = ρ

/-- No physical operation can reconstruct the infalling state from the radiation. -/
def Result (w : World) : Prop :=
  ∀ R : Matrix (Fin w.n) (Fin w.n) ℂ →ₗ[ℂ] Matrix (Fin w.n) (Fin w.n) ℂ, ¬ IsRecovery w R
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**Match.** The English and the Lean say the same thing: no linear, positivity-preserving R satisfies R(evap ρ) = ρ for all ρ. The extra remarks are labelled as commentary: R need not be completely positive or trace-preserving, a linear inverse can still exist, and partial depolarisation is an example. They don't add to what is claimed.

**From the wild part.** No. The Result is the contrapositive of standard linear algebra about the positive semidefinite cone, together with the modelling assumptions:
- If evap is positive and has a positive inverse, it is an order isomorphism of the cone.
- An order isomorphism sends extreme rays to extreme rays. Here the extreme rays are the pure states, so pure states go to pure states.
- Steps 3–7 of the proof just re-derive that extreme-ray fact by hand.

So "Hypothesis → Result" only says: a positive, trace-preserving map that turns some pure state into a mixed one has no positive left inverse. That is a definition of "information loss" (non-purity-preserving) turned into "irreversible by physical operations." It is a mathematical fact about such maps, true whether or not black holes do it. The physics is only in which world you pick, and the theorem assumes it rather than tests it. Nothing about horizons, Hawking radiation or holography enters; evap could be any noisy channel. The "pure → mixed is irreversible" message is also already stated in the cited source (Unruh–Wald, arXiv:1703.02140).

**Novelty.** Known. The standard result is that a channel can be exactly inverted by another channel only if it is unitary. The positive-but-not-CP version follows from the order-isomorphism and extreme-ray facts above, which go back to Kadison and Wigner-type results on symmetries. Search: "quantum channel inverse positive map implies unitary purity preserving extreme rays order isomorphism PSD cone." The search didn't find one paper stating this exact positive-R version, but the ingredients are textbook. A small plus is that R is only assumed positive, not completely positive.

**Verdict:** Not worth keeping. It is a correctly formalised textbook fact, restated in black-hole language.

Sources:
- [Quasi-inversion of quantum and classical channels (arXiv:2104.06062)](https://arxiv.org/pdf/2104.06062): "a quantum channel can be exactly inverted only if it is a unitary transformation"
- [Choi matrices revisited (arXiv:2206.09324)](https://arxiv.org/pdf/2206.09324): complete order isomorphisms
- [Wigner's Theorem (arXiv:0904.4589)](https://ar5iv.arxiv.org/html/0904.4589)
- [Exploring boundaries of quantum convex structures (arXiv:1504.00477)](https://arxiv.org/pdf/1504.00477)
- [Unruh & Wald (arXiv:1703.02140)](https://arxiv.org/abs/1703.02140)
