# Information loss is generic along every real line of superpositions

- Hypothesis: #43 Black holes really destroy information ([file](../../hypotheses/043-black-holes-really-destroy-information.md), [Lean](../../formal/H043.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [043-information-loss-is-generic-along-every-real-line-of-superpo-try2.lean](043-information-loss-is-generic-along-every-real-line-of-superpo-try2.lean)

## Result
Suppose evaporation sends some normalised pure state ψ to a mixed state. Then the same ψ has a stronger property. Take any direction φ in the asymptotic Hilbert space. Along the real line of superpositions ψ + tφ (t real), only finitely many members come out with pure radiation. Every other member of the line evaporates into mixed radiation.

Purity is tested through the defect D(v) = Tr(evap(|v⟩⟨v|)²) − ⟨v|v⟩². This vanishes exactly when the normalised version of v (v ≠ 0) comes out pure. Result says that for every φ the set {t ∈ ℝ : D(ψ + tφ) = 0} is finite.

In physical terms, a single example of information loss cannot be an isolated, fine-tuned exception. Infalling states that are "protected" from losing information cannot fill any interval of superpositions through a lossy state.

## How it follows from the hypothesis
1. (`pureState_line`) For real t, |ψ + tφ⟩⟨ψ + tφ| = |ψ⟩⟨ψ| + t(|ψ⟩⟨φ| + |φ⟩⟨ψ|) + t²|φ⟩⟨φ|. This uses the fact that the complex conjugate of a real t is t.
2. (`evap_line`) evap is linear, so the radiation state is a + t·b + t²·c for three fixed matrices a, b, c.
3. (`trace_sq_line`) Tr((a + tb + t²c)²) expands as a polynomial of degree at most 4 in t, with coefficients that are traces of products of a, b, c.
4. (`dot_line`) The norm ⟨v|v⟩ of v = ψ + tφ is a quadratic polynomial in t.
5. (`defect_poly`) Putting steps 1 to 4 together, there is a single complex polynomial p, built from `quarticPoly`, with D(ψ + tφ) = p(t) for every real t.
6. (`main`, using the hypothesis) Take t = 0. The hypothesis says purity(evap|ψ⟩⟨ψ|) < 1 and ⟨ψ|ψ⟩ = 1. So Tr(evap(|ψ⟩⟨ψ|)²) ≠ 1, which means p(0) = D(ψ) ≠ 0.
7. (`finite_zeros`) Since p(0) ≠ 0, p is not the zero polynomial, so it has finitely many complex roots. The map t ↦ t from ℝ into ℂ is injective, so finitely many real t satisfy p(t) = 0. That is the set in Result.

## Why the hypothesis is needed
Step 6 is the only place where p is shown to be nonzero. Without information loss, p can vanish identically.

In `unitaryWorld`, evap is the identity. For every vector v, (|v⟩⟨v|)² = ⟨v|v⟩·|v⟩⟨v|, so the defect is ⟨v|v⟩² − ⟨v|v⟩² = 0. With φ = 0, the set of good t is then all of ℝ, which is infinite. So Result fails there, for every candidate ψ (`needs`).

The finiteness comes entirely from the nonzero value that information loss forces at t = 0, combined with the polynomial structure that linearity of evap imposes.

```lean
open Matrix

/-- Purity defect of the radiation produced from the (unnormalised) infalling
vector `v`: `Tr(evap(|v⟩⟨v|)²) - ⟨v|v⟩²`. For `v ≠ 0` it vanishes exactly when
the radiation from the pure state `v/‖v‖` has purity one. -/
def purityDefect (w : World) (v : Fin w.n → ℂ) : ℂ :=
  (w.evap (pureState v) * w.evap (pureState v)).trace - (star v ⬝ᵥ v) ^ 2

/-- There is a normalised infalling state `ψ` such that, along every real line of
superpositions `ψ + t φ`, only finitely many members evaporate to pure radiation. -/
def Result (w : World) : Prop :=
  ∃ ψ : Fin w.n → ℂ, star ψ ⬝ᵥ ψ = 1 ∧
    ∀ φ : Fin w.n → ℂ, {t : ℝ | purityDefect w (ψ + (t : ℂ) • φ) = 0}.Finite
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English text matches Result closely enough. Result only says that some normalised ψ exists (the same ψ the hypothesis gives) and that, for every φ, the set {t ∈ ℝ : D(ψ + tφ) = 0} is finite. The claim that D(v) = 0 exactly when the normalised v comes out pure is correct: purity(evap(v v†/‖v‖²)) = Tr(evap(vv†)²)/‖v‖⁴. Positivity together with trace preservation gives purity ≤ 1, so D ≠ 0 means the state is mixed. One small slip: "every other member … evaporates into mixed radiation" ignores the single point where ψ + tφ might equal 0. That is a harmless caveat. The physics reading ("cannot be fine-tuned", "protected states cannot fill an interval") goes a bit beyond the maths but does not misstate it.
- **From the wild part.** The hypothesis is used only to get one nonzero value, D(ψ) ≠ 0 at t = 0. The rest is standard mathematics. Linearity of evap is a modelling assumption, and it makes D along a real line a polynomial in t of degree at most 4. A polynomial that is not identically zero has finitely many roots. So the theorem is really: "a polynomial that is nonzero at one point has finitely many zeros", with non-unitarity used once as that point. That is a trivial, instantiated use of the hypothesis. Nothing in the proof uses anything specific to black holes, Hawking's superscattering argument, or anything beyond "the map is not purity-preserving somewhere". The same argument works for any linear map and any polynomial quantity that is nonzero at one point. That information loss is "generic" (an open, dense, Zariski-open set) once it happens anywhere is standard algebraic-geometry folklore. The `needs` example with φ = 0 in the unitary world only shows the hypothesis is formally necessary, not that it does any real work.
- **Worth keeping?** No. Remove it as a dressed-up statement that a nonzero polynomial has finitely many roots.
- **Novelty.** One search ("superscattering operator pure to mixed generic set of states open dense purity polynomial information loss") found no paper stating this exact result. I'm calling it KNOWN anyway, from my own judgement: it is a direct, textbook consequence of polynomial root finiteness, which is the reason for that answer, not the search. Background on purity Tr(ρ²) under scattering and channels: [arXiv:1110.6815](https://arxiv.org/pdf/1110.6815), [arXiv:1902.00967](https://arxiv.org/pdf/1902.00967), [arXiv:quant-ph/0403093](https://arxiv.org/pdf/quant-ph/0403093). Source of the hypothesis: https://arxiv.org/abs/1703.02140.
