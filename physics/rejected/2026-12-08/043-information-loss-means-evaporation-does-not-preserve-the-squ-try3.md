# Information loss means evaporation does not preserve the square of some Hermitian operator

- Hypothesis: #43 Black holes really destroy information ([file](../../hypotheses/043-black-holes-really-destroy-information.md), [Lean](../../formal/H043.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [043-information-loss-means-evaporation-does-not-preserve-the-squ-try3.lean](043-information-loss-means-evaporation-does-not-preserve-the-squ-try3.lean)

## Result
In every world where the hypothesis holds, there is a Hermitian matrix `A` with

  evap(A·A) ≠ evap(A)·evap(A).

So evaporation is not a Jordan homomorphism of the matrix algebra. Unitary evolution `ρ ↦ UρU†` preserves squares. So does antiunitary evolution such as time reversal (`ρ ↦ Uρᵀ U†`). Evaporation can therefore be neither. More generally, the dynamics cannot respect the relation `A² = A` between operators. In physical terms, a sharp yes/no proposition about the infalling matter does not become a sharp proposition about the radiation.

## How it follows from the hypothesis
1. The hypothesis gives a normalised `ψ` with `purity (evap |ψ⟩⟨ψ|) < 1`. Let `P = |ψ⟩⟨ψ|`.
2. `P` is Hermitian: taking the conjugate transpose of `(ψ_i ψ̄_j)` gives the same matrix.
3. `P` is idempotent. Each term of `(P·P)_ij` is `ψ_i ψ̄_j · (ψ̄_k ψ_k)`. Summing over `k` and using normalisation gives `ψ_i ψ̄_j`.
4. `Tr P = Σ_k ψ_k ψ̄_k = 1`, again by normalisation.
5. Suppose evap preserved the square of `P`. Then `evap P = evap(P·P) = evap P · evap P`. This gives `purity(evap P) = Re Tr(evap P)`, and trace preservation makes that equal to `Re Tr P = 1`.
6. This contradicts step 1, so `A = P` is a Hermitian matrix whose square is not preserved.

## Why the hypothesis is needed
In `unitaryWorld` (n = 1, evap = identity), every square is preserved, since `id(A·A) = id A · id A`. So `Result` fails there. Without information loss, unitary dynamics gives a consistent world that keeps the algebra of observables intact.

```lean
open Matrix
open scoped ComplexOrder

/-- Evaporation fails to preserve the square of some Hermitian operator:
it is not a Jordan homomorphism, so it is implemented by no unitary and
no antiunitary symmetry. -/
def Result (w : World) : Prop :=
  ∃ A : Matrix (Fin w.n) (Fin w.n) ℂ, Aᴴ = A ∧ w.evap (A * A) ≠ w.evap A * w.evap A
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The formal `Result` says only one thing: some Hermitian A has evap(A·A) ≠ evap(A)·evap(A). The English goes further.
  - It says "the dynamics cannot respect A² = A" and that "a sharp yes/no proposition about the infalling matter does not become a sharp proposition about the radiation." Those are statements about projections being sent to non-projections. `Result` doesn't say that; only the proof sketch does, using P = |ψ⟩⟨ψ|.
  - The lines about "no unitary and no antiunitary symmetry" are commentary added on top, not part of the formal statement.
  - Since the English is stronger than `Result`, I answer NO.

- **FROM_WILD:** The result is a restatement of the hypothesis.
  - For a density matrix ρ with trace 1, purity Tr(ρ²) = 1 holds exactly when ρ² = ρ. So "evap sends some pure P to a state with purity < 1" means "evap(P) is not idempotent."
  - Since P·P = P, that is evap(P·P) ≠ evap(P)·evap(P), which is what `Result` asserts.
  - The only modelling input used is trace preservation (to get Tr evap(P) = 1). Positivity isn't even used.
  - Nothing about black holes, evaporation or holography plays any role. The Hawking framing is decorative. Any trace-preserving positive map that is not pure-to-pure would do, e.g. any decoherence channel.
  - The `notAlways` witness is a 1-dimensional identity map, which is trivial.

- **NOVELTY:** This is well-known mathematics.
  - Wigner's and Kadison's theorems say that symmetries preserving pure states, or Jordan structure, are implemented by unitary or antiunitary operators. Davies, and Busch on "pure" stochastic maps, give related versions: positive maps that keep rank-one or pure states rank-one or pure are unitary or antiunitary conjugations. Several of these versions assume the map is surjective or bijective.
  - That Hawking's superscattering operator $ ≠ S S† when pure states go to mixed ones is the textbook content of Hawking's 1976 argument itself.
  - The Lean result is the trivial direction (not pure-preserving ⇒ not a Jordan homomorphism) for a single projection. Not worth keeping.

Searches: "positive trace-preserving map preserves pure states iff unitary or antiunitary Jordan homomorphism Kadison Wigner".

Sources:
- [Grabowski–Kuś–Marmo, Wigner's Theorem and geometry of extreme positive maps (arXiv 0904.4589)](https://arxiv.org/pdf/0904.4589)
- [Busch, stochastic maps / pure stochastic isometries (arXiv 1303.6624)](https://pdf.arxiv.org/pdf/1303.6624)
- [Symmetry witnesses (arXiv 1703.05546)](https://ar5iv.labs.arxiv.org/html/1703.05546)
- [Mathematical Foundations of QM: Wigner and Kadison theorems (arXiv 1508.06951)](https://arxiv.org/pdf/1508.06951)
- [Unruh–Wald, Information loss (arXiv 1703.02140)](https://arxiv.org/abs/1703.02140)
