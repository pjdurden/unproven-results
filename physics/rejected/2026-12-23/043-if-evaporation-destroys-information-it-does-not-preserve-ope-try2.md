# If evaporation destroys information, it does not preserve operator squares, so no unitary or antiunitary symmetry can implement it

- Hypothesis: #43 Black holes really destroy information ([file](../../hypotheses/043-black-holes-really-destroy-information.md), [Lean](../../formal/H043.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [043-if-evaporation-destroys-information-it-does-not-preserve-ope-try2.lean](043-if-evaporation-destroys-information-it-does-not-preserve-ope-try2.lean)

## Result
Suppose collapse followed by evaporation turns some pure state into a mixed one. Then the superscattering map `evap` is not a Jordan homomorphism. That means there is an operator `A` with `evap(A²) ≠ evap(A)²`.

In finite dimensions, the symmetries of quantum mechanics act on observables as Jordan maps. These are unitary conjugations `ρ ↦ UρU†` and antiunitary, time-reversal type maps `ρ ↦ Uρᵀ U†`. Both preserve squares. So under the hypothesis, the final radiation is not related to the infalling matter by any symmetry transformation, unitary or antiunitary. The process also fails to keep the algebraic structure of observables. Some operator squared does not evolve into the evolved operator squared.

## How it follows from the hypothesis
1. The hypothesis gives a normalised `ψ` (`ψ†ψ = 1`) with `purity(evap(P)) < 1`, where `P = |ψ⟩⟨ψ|`.
2. Normalisation makes `P` a projector: `P·P = |ψ⟩(⟨ψ|ψ⟩)⟨ψ| = P` (lemma `pure_idem`).
3. Normalisation also gives `Tr P = 1` (lemma `pure_trace`).
4. Suppose, for contradiction, that `evap(A·A) = evap(A)·evap(A)` for every `A`. Take `A = P` and use step 2. Then `evap(P) = evap(P)·evap(P)`, so the output state is idempotent.
5. Then `purity(evap P) = Re Tr(evap(P)²) = Re Tr(evap P) = Re Tr P = 1`. This uses trace preservation and step 3.
6. That contradicts `purity(evap P) < 1`. So some `A` has `evap(A²) ≠ evap(A)²`.

## Why the hypothesis is needed
In a world with unitary evolution (`unitaryWorld`, where `evap = id`), `evap(A·A) = evap(A)·evap(A)` holds for every `A`, so the Result fails. The same is true for any map `ρ ↦ UρU†` or `ρ ↦ UρᵀU†`. The step that rules out square preservation is exactly the conversion of a pure state into a mixed one. The modelling axioms alone allow evolutions that preserve squares.

```lean
/-- Evaporation fails to preserve operator squares: it is not a Jordan
homomorphism, so it is not implemented by any unitary or antiunitary symmetry. -/
def Result (w : World) : Prop :=
  ∃ A : Matrix (Fin w.n) (Fin w.n) ℂ, w.evap (A * A) ≠ w.evap A * w.evap A
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** Result says only that some A has evap(A²) ≠ evap(A)². The English adds "so no unitary or antiunitary symmetry can implement it". That addition is safe. Unitary conjugation preserves squares, and so does the antiunitary map ρ ↦ UρᵀU†, because (A²)ᵀ = (Aᵀ)². So the extra sentence is just the contrapositive, and the English is fine.
- **FROM_WILD: NO.** Under the modelling axioms, the Result is basically the hypothesis said again in different words. The argument is the standard fact that a trace-preserving map that preserves squares sends projectors to projectors, so it sends pure states to pure states. Turn that around and "takes some pure state to a mixed one" becomes "does not preserve squares". That is textbook operator algebra, not physics:
  - Jordan maps send projections to projections.
  - Kadison: order automorphisms are Jordan automorphisms.
  - Wigner/Kadison: symmetries are unitary or antiunitary.

  The physically wild part, that black holes destroy information, does no work in the proof. Any map that mixes states, such as the depolarising witness, gives the Result at once. "Not unitary" and "not a Jordan/Wigner symmetry" are the same claim for this class of maps. So the hypothesis enters only through a near-equivalent restatement.
- **NOVELTY: KNOWN.** Two known results cover it:
  - Hawking (1976) already said the superscattering matrix $ cannot be factorised as SS† when pure states become mixed. That is the same "no unitary implementation" claim.
  - The algebraic step is covered by Kadison's and Wigner's theorems. Sources: [Landsman–Rang, arXiv:1911.06635](https://arxiv.org/abs/1911.06635), [arXiv math/0409011](https://arxiv.org/pdf/math/0409011), and [Alfsen–Shultz, Acta Math 144, "State spaces of C*-algebras"](https://projecteuclid.org/journals/acta-mathematica/volume-144/issue-none/State-spaces-of-C-algebras/10.1007/BF02392126.pdf).

  My one search didn't turn up a source stating the exact purity lemma in this form, but it is a one-line fact.
- **Verdict.** Not worth keeping. It's a correctly formalised but trivial reformulation of "evolution is non-unitary".
