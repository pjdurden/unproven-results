# Information loss caps the certainty of every outgoing test below 1

- Hypothesis: #43 Black holes really destroy information ([file](../../hypotheses/043-black-holes-really-destroy-information.md), [Lean](../../formal/H043.lean))
- Date: 2026-11-29
- Status: REJECTED
- Lean: [043-information-loss-caps-the-certainty-of-every-outgoing-test-b-try3.lean](043-information-loss-caps-the-certainty-of-every-outgoing-test-b-try3.lean)

## Result
Take any world where evaporation turns some pure state ψ into a mixed one. Then there is a single number c < 1 with the following property. Prepare the infalling matter in ψ and measure the radiation with any yes/no test "is the radiation in the pure state φ?". The probability of "yes", ⟨φ| evap(|ψ⟩⟨ψ|) |φ⟩, is at most c for every unit vector φ.

So nothing measured at infinity can confirm the outgoing radiation with certainty, even when the observer knows exactly which pure state fell in. The gap from certainty is also uniform over all tests. The proof gives an explicit bound: c = √(Tr σ²), where σ is the final state.

## How it follows from the hypothesis
1. Let σ = evap(|ψ⟩⟨ψ|), where ψ is the normalised pure state from the hypothesis. The projector |ψ⟩⟨ψ| is positive semidefinite, and evap preserves positivity, so σ is positive semidefinite and therefore Hermitian.
2. Because σ is Hermitian, σ_ji = conj(σ_ij). So the purity Tr(σ²) = Σ_ij σ_ij σ_ji equals Σ_ij |σ_ij|², the squared Hilbert–Schmidt norm (`purity_eq`).
3. Lemma `cs`: if v is normalised, then |Σ_j a_j v_j|² ≤ Σ_j |a_j|². This uses the triangle inequality and then the real Cauchy–Schwarz inequality.
4. Fix a unit vector φ. Apply step 3 to each row of σ to get |(σφ)_i|² ≤ Σ_j |σ_ij|². Apply it once more to ⟨φ, σφ⟩ to get |⟨φ|σ|φ⟩|² ≤ Σ_i |(σφ)_i|². Chaining these with step 2 gives (Re⟨φ|σ|φ⟩)² ≤ |⟨φ|σ|φ⟩|² ≤ Tr(σ²) (`fid_sq_le`).
5. Set c = √(Tr σ²). The hypothesis says Tr σ² < 1, so c < 1. Step 4 gives Re⟨φ|σ|φ⟩ ≤ |Re⟨φ|σ|φ⟩| ≤ c for every unit φ (`main`).

## Why the hypothesis is needed
In the unitary world (n = 1, evap = id), any normalised ψ gives σ = |ψ⟩⟨ψ| = 1. Then the test φ = ψ returns "yes" with probability exactly 1, so no c < 1 can work (`needs`).

The hypothesis is what produces the gap. Steps 2 to 4 bound every test probability by √(Tr σ²), and the bound falls below 1 only because evaporation made the state mixed.

```lean
open Matrix
open scoped ComplexOrder

/-- Probability (real part of the expectation) that a state `σ` passes the
yes/no test "is the system in the pure state `φ`?". -/
def fidelityWith {n : ℕ} (σ : Matrix (Fin n) (Fin n) ℂ) (φ : Fin n → ℂ) : ℝ :=
  (star φ ⬝ᵥ (σ *ᵥ φ)).re

/-- Some normalised pure infalling state yields radiation that no outgoing pure-state
test can confirm with certainty: all test probabilities are bounded by one `c < 1`. -/
def Result (w : World) : Prop :=
  ∃ ψ : Fin w.n → ℂ, star ψ ⬝ᵥ ψ = 1 ∧ ∃ c : ℝ, c < 1 ∧
    ∀ φ : Fin w.n → ℂ, star φ ⬝ᵥ φ = 1 → fidelityWith (w.evap (pureState ψ)) φ ≤ c
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English matches the Lean `Result`. Both say there is a normalised ψ and a single c < 1 such that Re⟨φ|σ|φ⟩ ≤ c for every unit φ. The claim that the bound is uniform over tests is correct, and c = √(Tr σ²) is just how the proof picks c. One wording issue: "nothing measured at infinity can confirm the outgoing radiation with certainty" stretches past the Lean statement, which only covers rank-1 tests of the form "is it in pure state φ?". Tests with higher-rank projectors, such as the trivial test 𝟙, can still succeed with certainty. Read as "confirm that the radiation is in a given pure state", the English is accurate.
- **FROM_WILD (NO):** The result is the elementary fact that a mixed density matrix has λ_max < 1. The argument is: Tr σ = 1 because evap preserves trace, σ is positive semidefinite because evap preserves positivity, and then ⟨φ|σ|φ⟩ ≤ λ_max ≤ √(Σλᵢ²) = √(Tr σ²) < 1. The proof's sum-over-entries form via Cauchy–Schwarz does the same job. "Purity < 1" and "no pure-state test passes with certainty" are really the same definition of a mixed state, so the result restates the hypothesis rather than deriving something from it. None of the physics enters: the evaporation process, non-unitarity, Hawking's superscattering operator and the holography debate are all unused. The same theorem holds for any positivity-preserving, trace-preserving map, such as a depolarising channel in a lab, as long as some pure input comes out mixed. The `needs` example (n = 1, identity map) only shows that a pure output fidelity can reach 1. That is true by definition, not a sign that the black-hole hypothesis matters.
- **NOVELTY (KNOWN):** The chain F ≤ λ_max ≤ √(Tr ρ²) is textbook linear algebra: the Rayleigh quotient plus λ_max² ≤ Σλᵢ². The standard purity facts (1/d ≤ Tr ρ² ≤ 1, with equality only for pure states) appear in the sources below. My search did not find this exact chain written out in one place, but it follows in a single line from those facts. It is not a research result.
- **Verdict:** Not worth keeping. It is a definitional consequence of "mixed state" with a physics label attached, and it adds nothing about black-hole information loss.

Sources:
- [arXiv quant-ph/0204159](https://arxiv.org/abs/quant-ph/0204159)
- [On the maximum purity of absolutely separable bipartite states (arXiv 2510.19508)](https://arxiv.org/pdf/2510.19508)
- [Fundamental limitations on entanglement extraction from purity (arXiv 2605.29197)](https://arxiv.org/pdf/2605.29197)
- [Lectures on Open Systems and Cosmology (arXiv 2607.14351)](https://arxiv.org/pdf/2607.14351)
- Hypothesis source: [arXiv 1703.02140](https://arxiv.org/abs/1703.02140)
