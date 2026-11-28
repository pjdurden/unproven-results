open MeasureTheory

/-- The exponential character `x ↦ exp(2πi ⟨l, x⟩)` on `ℝ^d` (modelled as `Fin d → ℝ`
with Lebesgue measure). -/
def expChar {d : ℕ} (l x : Fin d → ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((∑ i, l i * x i : ℝ)) : ℂ))

/-- `Ω` is spectral: there is a frequency set `Λ` such that the exponentials
`{e_l | l ∈ Λ}` restricted to `Ω` form an orthogonal basis of `L²(Ω)`. In other words,
they are pairwise orthogonal in `L²(Ω)`, and only the zero function (a.e.) in `L²(Ω)` is
orthogonal to all of them. -/
def IsSpectral {d : ℕ} (Ω : Set (Fin d → ℝ)) : Prop :=
  ∃ Λ : Set (Fin d → ℝ),
    (∀ l ∈ Λ, ∀ m ∈ Λ, l ≠ m →
      ∫ x in Ω, expChar l x * starRingEnd ℂ (expChar m x) = 0) ∧
    (∀ f : (Fin d → ℝ) → ℂ, MemLp f 2 (volume.restrict Ω) →
      (∀ l ∈ Λ, ∫ x in Ω, f x * starRingEnd ℂ (expChar l x) = 0) →
      f =ᵐ[volume.restrict Ω] 0)

/-- `Ω` tiles `ℝ^d` by translations: there is a translation set `T` with
`∑_{t ∈ T} 1_Ω(x - t) = 1` for almost every `x`. -/
def IsTranslationalTile {d : ℕ} (Ω : Set (Fin d → ℝ)) : Prop :=
  ∃ T : Set (Fin d → ℝ),
    ∀ᵐ x ∂(volume : Measure (Fin d → ℝ)),
      (∑' t : T, Ω.indicator (fun _ => (1 : ENNReal)) (x - (t : Fin d → ℝ))) = 1

/-- Fuglede's conjecture in dimensions 1 and 2: a measurable set of finite positive
Lebesgue measure in `ℝ` or `ℝ²` is spectral if and only if it tiles by translations. -/
def Hypothesis : Prop :=
  ∀ d : ℕ, (d = 1 ∨ d = 2) →
    ∀ Ω : Set (Fin d → ℝ), MeasurableSet Ω →
      0 < volume Ω → volume Ω < ⊤ →
        (IsSpectral Ω ↔ IsTranslationalTile Ω)