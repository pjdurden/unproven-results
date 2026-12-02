# Information loss puts a ceiling below certainty on every unital decoding of the radiation

- Hypothesis: #43 Black holes really destroy information ([file](../../hypotheses/043-black-holes-really-destroy-information.md), [Lean](../../formal/H043.lean))
- Date: 2026-12-02
- Status: REJECTED
- Lean: [043-information-loss-puts-a-ceiling-below-certainty-on-every-uni-try3.lean](043-information-loss-puts-a-ceiling-below-certainty-on-every-uni-try3.lean)

## Result
Suppose that in some world a normalised pure infalling state evaporates into a mixed state. Then there is such a normalised pure state ψ and a constant c < 1 with this property: for every later process D that is linear, unital (D(1) = 1) and positive (it sends operators with nonnegative expectation values in every normalised state to operators with the same property), and for every normalised outgoing pure state χ, the expectation value ⟨χ| D(evap(|ψ⟩⟨ψ|)) |χ⟩ is at most c.

D does not need to preserve trace. The class includes every unitary evolution, every random mixture of unitaries and every dephasing. So no later processing of this kind can make the radiation of ψ pass any pure-state test, the test for ψ itself included, with probability above c. The same gap c applies to every such decoder and every target state.

## How it follows from the hypothesis
1. (`ps_psd`, `main`) The pure state |ψ⟩⟨ψ| is positive semidefinite. So `pos_pres` makes σ = evap(|ψ⟩⟨ψ|) positive semidefinite, and in particular Hermitian.
2. (`trace_mul_ps`, `ps_mulVec`, `ps_herm`) For a unit vector x, with P = |x⟩⟨x|: Tr(σP) = Tr(Pσ) = ⟨x|σ|x⟩, Tr(P²) = 1, and P is Hermitian.
3. (`tr_ct_nonneg`) For any matrix M, Re Tr(MᴴM) ≥ 0, because MᴴM is positive semidefinite.
4. (`expVal_sq_le`) Apply step 3 to M = σ − r·P with r = Re⟨x|σ|x⟩. M is Hermitian. Expanding with step 2 gives 0 ≤ Re Tr σ² − r². So (Re⟨x|σ|x⟩)² ≤ purity(σ) for every unit vector x.
5. (`main`) Set c = (1 + purity σ)/2. The hypothesis gives c < 1. Since (1 − r)² ≥ 0 and r² ≤ purity σ, every unit vector x has Re⟨x|σ|x⟩ ≤ c. So c·1 − σ has nonnegative expectation value in every normalised state.
6. (`expVal_smul_one_sub`, `main`) D is positive, linear and unital, so D(c·1 − σ) = c·1 − D(σ) also has nonnegative expectation values. For a unit vector χ this gives ⟨χ|D(σ)|χ⟩ ≤ c.

## Why the hypothesis is needed
In `unitaryWorld` the evolution is the identity, and the identity is a unital positive map. The radiation of any normalised ψ is then |ψ⟩⟨ψ| itself. It passes the test χ = ψ with probability exactly 1, which is above every c < 1, so Result fails (`needs`). The only input that pushes the ceiling below 1 is purity(σ) < 1, which is exactly the information-loss claim. Step 4 turns that claim into a gap that holds for all unital decoders and all target states at once.

```lean
open Matrix
open scoped ComplexOrder

/-- Expectation value `Re ⟨x| A |x⟩` of the operator `A` in the state vector `x`. -/
def expVal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) : ℝ :=
  (star x ⬝ᵥ (A *ᵥ x)).re

/-- `A` has nonnegative expectation value in every normalised state. -/
def NonnegObs {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ x : Fin n → ℂ, star x ⬝ᵥ x = 1 → 0 ≤ expVal A x

/-- A later process that is linear, unital and positive: it exports no entropy.
Unitary evolutions and random mixtures of them are examples. Trace preservation
is not required. -/
def UnitalPositive {n : ℕ}
    (D : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ) : Prop :=
  D 1 = 1 ∧ ∀ A, NonnegObs A → NonnegObs (D A)

/-- Some normalised infalling pure state has radiation that no unital positive
post-processing can bring above a fixed probability `c < 1` of passing any
pure-state test. -/
def Result (w : World) : Prop :=
  ∃ ψ : Fin w.n → ℂ, star ψ ⬝ᵥ ψ = 1 ∧ ∃ c : ℝ, c < 1 ∧
    ∀ D : Matrix (Fin w.n) (Fin w.n) ℂ →ₗ[ℂ] Matrix (Fin w.n) (Fin w.n) ℂ,
      UnitalPositive D → ∀ χ : Fin w.n → ℂ, star χ ⬝ᵥ χ = 1 →
        expVal (D (w.evap (pureState ψ))) χ ≤ c
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English statement fits Result. Quantifiers: one ψ and one c < 1 work for every unital positive linear D and every unit χ, with no trace preservation needed. One wording problem: calling ⟨χ|D(σ)|χ⟩ a "probability of passing a pure-state test" only makes sense when D(σ) is still a state. D is not required to preserve trace, so D(σ) may not be one. This is loose phrasing, not a false claim.
- **Doesn't depend on the wild part.** The hypothesis is used, but only for one standard fact: a normalised PSD matrix (trace 1 because of `trace_pres`) with purity below 1 has largest eigenvalue λ_max ≤ √purity < 1. So σ ≤ λ_max·1, and that ordering is just the definition of a mixed state written another way. The rest is textbook operator theory. A positive unital map preserves operator order, so D(σ) ≤ λ_max·D(1) = λ_max·1 (Russo–Dye / Kadison: a unital positive map has norm ‖D‖ = ‖D(1)‖ = 1). So the Result is "a mixed state has λ_max < 1, and unital positive maps can't raise it." It is a restatement of mixedness pushed through known maths and adds no physics. The "Why the hypothesis is needed" section only shows the hypothesis is logically necessary. It doesn't show that the consequence is non-trivial.
- **Also known in physics.** It's standard in quantum information that unital channels can't purify: their outputs are majorized by their inputs (Uhlmann). Unitaries, mixtures of unitaries and dephasing are the textbook examples. For black holes this is the familiar point that unitary post-processing of mixed radiation can't recover a pure state. The constant c = (1+purity)/2 is weaker than the tight bound √purity, or λ_max itself.
- **Searches.** I ran one query on Russo–Dye / norm of unital positive maps / unital channels and purity. It confirmed the operator-norm results. It returned nothing on the purity/majorization side, so that part relies on standard textbook knowledge and I didn't confirm it with a source here.
- **Verdict.** Not worth keeping.

Sources:
- [Russo–Dye theorem (Wikipedia)](https://en.wikipedia.com/wiki/Russo%E2%80%93Dye)
- [On the Russo-Dye Theorem for positive linear maps (arXiv:1911.10573)](https://arxiv.org/pdf/1911.10573)
- [Contractivity of positive and trace preserving maps under L_p norms (math-ph/0601063)](https://arxiv.org/pdf/math-ph/0601063)
- [arXiv:2512.19922](https://arxiv.org/pdf/2512.19922)
- [arXiv:1307.5370](https://arxiv.org/pdf/1307.5370)
