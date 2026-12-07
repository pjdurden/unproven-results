# If black holes destroy information, every infalling state has arbitrarily close states whose radiation is mixed

- Hypothesis: #43 Black holes really destroy information ([file](../../hypotheses/043-black-holes-really-destroy-information.md), [Lean](../../formal/H043.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [043-if-black-holes-destroy-information-every-infalling-state-has-try3.lean](043-if-black-holes-destroy-information-every-infalling-state-has-try3.lean)

## Result
Suppose evaporation turns at least one pure state into a mixed state. Take any infalling pure state φ, including one whose radiation stays pure, and any ε > 0. Then there is an infalling state χ with ‖χ − φ‖² < ε whose final radiation ρ = evap(|χ⟩⟨χ|) is mixed. Since Tr ρ = ⟨χ|χ⟩, "mixed" here means Tr(ρ²) ≠ (Tr ρ)². So information loss cannot be confined to a fine-tuned set of special states. The set of states whose radiation stays pure contains no open set, because every state has information-losing states arbitrarily close to it.

## How it follows from the hypothesis
1. Take the hypothesis witness ψ, with ⟨ψ|ψ⟩ = 1 and purity(evap|ψ⟩⟨ψ|) < 1. Fix any φ and consider the real line of states χ_t = φ + tψ.
2. **Expanding the projector** (`pure_line`): |χ_t⟩⟨χ_t| = |φ⟩⟨φ| + t(|φ⟩⟨ψ| + |ψ⟩⟨φ|) + t²|ψ⟩⟨ψ|.
3. **Linearity**: evap(|χ_t⟩⟨χ_t|) = a + t b + t² c, where a, b and c are the images of the three pieces. Here c is the radiation produced from ψ.
4. **Expanding the purity** (`trace_sq_expand`, `purity_expand`): Tr((a + tb + t²c)²) is a real polynomial in t of degree at most 4. Its t⁴ coefficient is Tr(c²) = purity(evap|ψ⟩⟨ψ|).
5. **Expanding the norm** (`dot_line`): ⟨χ_t|χ_t⟩ = ⟨φ|φ⟩ + t·2Re⟨φ|ψ⟩ + t². Its square is a quartic in t with leading coefficient 1.
6. **A nonzero polynomial** (`exists_poly`, `diff_poly'`): D(t) = Tr(ρ_t²) − ⟨χ_t|χ_t⟩² is a real polynomial whose t⁴ coefficient is purity(evap|ψ⟩⟨ψ|) − 1. The hypothesis makes this coefficient negative, so D is not the zero polynomial. This is the only step that uses the hypothesis.
7. **Choosing t**: a nonzero polynomial has finitely many roots, and the interval (0, min(1, ε)) is infinite. So some t in that interval has D(t) ≠ 0. Then χ = φ + tψ satisfies ‖χ − φ‖² = t² < ε, and its radiation is not pure.

## Why the hypothesis is needed
In `unitaryWorld` (evap is the identity on ℂ¹), every state χ gives radiation |χ⟩⟨χ| with Tr(ρ²) = ⟨χ|χ⟩² exactly. No state anywhere, near φ = 0 or elsewhere, produces mixed radiation, so Result fails. More generally, if evaporation sends every pure state to a pure state, D is identically zero along every line, and the argument breaks down at step 6.

```lean
open Matrix
open scoped ComplexOrder

/-- Near every infalling state `φ` (within any `ε`, in squared norm) there is an
infalling state `χ` whose final radiation `ρ = evap |χ⟩⟨χ|` is not pure:
`Tr(ρ²) ≠ (Tr ρ)²`, using `Tr ρ = ⟨χ|χ⟩`. -/
def Result (w : World) : Prop :=
  ∀ φ : Fin w.n → ℂ, ∀ ε : ℝ, 0 < ε → ∃ χ : Fin w.n → ℂ,
    (star (χ - φ) ⬝ᵥ (χ - φ)).re < ε ∧
    purity (w.evap (pureState χ)) ≠ (star χ ⬝ᵥ χ).re ^ 2
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English matches Result, with only small issues. φ and χ are vectors that need not be normalised, which the English partly hides by calling them "states". The test Tr(ρ²) ≠ (Tr ρ)² does mean mixed, because ρ is positive semidefinite and Tr ρ = ⟨χ|χ⟩. "Contains no open set" (in ℂⁿ, not on the unit sphere) means the same thing as Result.
- **FROM_WILD: NO, because Result is just the hypothesis restated.** Under the World assumptions (linear, trace-preserving, positivity-preserving), Result also implies Hypothesis:
  - Result gives some χ with D(χ) ≠ 0, where D(χ) = Tr(ρ²) − ⟨χ|χ⟩².
  - χ cannot be 0, because then both sides are 0.
  - Scale χ to length 1. Purity scales by |c|⁴, so the normalised state's purity is still ≠ 1. Positive semidefiniteness gives Tr ρ² ≤ (Tr ρ)², so the purity is < 1. That is Hypothesis.
  
  So the two are equivalent. The only content added is a routine fact: a nonzero real polynomial (here a quartic in t) cannot vanish on an interval. All of the physics is in the hypothesis. The polynomial argument shows that a non-unitary map is non-unitary on a dense set, which is standard genericity. It says nothing new about black holes.
- **Physics.** In Hawking's superscattering picture, information loss is generic anyway: every infalling state comes out roughly thermal. A related known fact is that positive, trace-preserving maps that keep every pure state pure are essentially unitary or antiunitary (a Wigner-type result). "Information loss can't be confined to a fine-tuned set" is folklore, not a new result.
- **Searches.** I searched for "superscattering operator pure to mixed generic states nowhere dense purity-preserving linear map unitary". Nothing states this exact lemma, but nearby genericity results are standard, e.g. Clifton–Halvorson on dense/nowhere-dense sets of states ([quant-ph/9908028](https://arxiv.org/abs/quant-ph/9908028)). I'm marking it KNOWN because it is basic algebraic genericity and equivalent to the hypothesis, not because I found it published as stated.
- **Verdict:** not worth keeping. It's a reformulation of the hypothesis with a standard math step added.

Sources:
- [arXiv quant-ph/9908028](https://arxiv.org/abs/quant-ph/9908028)
- [arXiv 1612.02329](https://arxiv.org/pdf/1612.02329)
- [arXiv quant-ph/0403093](https://arxiv.org/pdf/quant-ph/0403093)
- [UCL PRE 109 034114](https://discovery.ucl.ac.uk/10189842/1/PhysRevE.109.034114.pdf)
