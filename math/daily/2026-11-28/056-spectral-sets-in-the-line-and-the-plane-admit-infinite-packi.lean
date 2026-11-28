-- @@ Hyp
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

-- @@ Stmt
open MeasureTheory

/-- Every spectral set of finite positive measure in `ℝ` or `ℝ²` admits an infinite family
of translates that are pairwise almost disjoint. -/
def Result : Prop :=
  ∀ d : ℕ, (d = 1 ∨ d = 2) →
    ∀ Ω : Set (Fin d → ℝ), MeasurableSet Ω →
      0 < volume Ω → volume Ω < ⊤ → IsSpectral Ω →
        ∃ T : Set (Fin d → ℝ), T.Infinite ∧
          ∀ s ∈ T, ∀ t ∈ T, s ≠ t →
            volume {x : Fin d → ℝ | x - s ∈ Ω ∧ x - t ∈ Ω} = 0

-- @@ Proof
open MeasureTheory

theorem vol_univ_pi (d : ℕ) (hd : d ≠ 0) :
    volume (Set.univ : Set (Fin d → ℝ)) = ⊤ := by
  rw [MeasureTheory.volume_pi, Measure.pi_univ]
  simp [Real.volume_univ, hd, ENNReal.pow_eq_top_iff]

theorem pack_of_tile {d : ℕ} (Ω : Set (Fin d → ℝ)) (T : Set (Fin d → ℝ))
    (hT : ∀ᵐ x ∂(volume : Measure (Fin d → ℝ)),
      (∑' t : T, Ω.indicator (fun _ => (1 : ENNReal)) (x - (t : Fin d → ℝ))) = 1)
    (s t : Fin d → ℝ) (hs : s ∈ T) (ht : t ∈ T) (hst : s ≠ t) :
    volume {x : Fin d → ℝ | x - s ∈ Ω ∧ x - t ∈ Ω} = 0 := by
  classical
  apply measure_mono_null _ (ae_iff.1 hT)
  intro x hx
  obtain ⟨h1, h2⟩ := hx
  show ¬ ((∑' u : T, Ω.indicator (fun _ => (1 : ENNReal)) (x - (u : Fin d → ℝ))) = 1)
  intro hsum
  have hne : (⟨s, hs⟩ : T) ≠ ⟨t, ht⟩ := fun h => hst (congrArg Subtype.val h)
  have key : (1 : ENNReal) + 1 ≤ 1 := by
    calc (1 : ENNReal) + 1
        = ∑ u ∈ ({⟨s, hs⟩, ⟨t, ht⟩} : Finset T),
            Ω.indicator (fun _ => (1 : ENNReal)) (x - (u : Fin d → ℝ)) := by
          rw [Finset.sum_pair hne, Set.indicator_of_mem h1, Set.indicator_of_mem h2]
      _ ≤ ∑' u : T, Ω.indicator (fun _ => (1 : ENNReal)) (x - (u : Fin d → ℝ)) :=
          ENNReal.sum_le_tsum _
      _ = 1 := hsum
  rw [one_add_one_eq_two] at key
  exact (not_le.2 ENNReal.one_lt_two) key

theorem infinite_of_tile {d : ℕ} (hd : d ≠ 0) (Ω : Set (Fin d → ℝ)) (hΩ : volume Ω < ⊤)
    (T : Set (Fin d → ℝ))
    (hT : ∀ᵐ x ∂(volume : Measure (Fin d → ℝ)),
      (∑' t : T, Ω.indicator (fun _ => (1 : ENNReal)) (x - (t : Fin d → ℝ))) = 1) :
    T.Infinite := by
  intro hfin
  have hcov : ∀ᵐ x ∂(volume : Measure (Fin d → ℝ)),
      x ∈ ⋃ t ∈ hfin.toFinset, {y : Fin d → ℝ | y - t ∈ Ω} := by
    filter_upwards [hT] with x hx
    by_contra hnot
    have hzero : (∑' t : T, Ω.indicator (fun _ => (1 : ENNReal)) (x - (t : Fin d → ℝ))) = 0 := by
      rw [ENNReal.tsum_eq_zero]
      intro t
      rw [Set.indicator_apply_eq_zero]
      intro ht
      exact absurd (Set.mem_iUnion₂.2 ⟨(t : Fin d → ℝ), hfin.mem_toFinset.2 t.2, ht⟩) hnot
    rw [hzero] at hx
    exact zero_ne_one hx
  set U : Set (Fin d → ℝ) := ⋃ t ∈ hfin.toFinset, {y : Fin d → ℝ | y - t ∈ Ω} with hU
  have hnull : volume Uᶜ = 0 := measure_mono_null (fun x hx => hx) (ae_iff.1 hcov)
  have h1 : volume (Set.univ : Set (Fin d → ℝ)) ≤ volume U := by
    calc volume (Set.univ : Set (Fin d → ℝ)) ≤ volume (U ∪ Uᶜ) := by
          rw [Set.union_compl_self]
      _ ≤ volume U + volume Uᶜ := measure_union_le _ _
      _ = volume U := by rw [hnull, add_zero]
  have h2 : volume U ≤ ∑ t ∈ hfin.toFinset, volume {y : Fin d → ℝ | y - t ∈ Ω} :=
    measure_biUnion_finset_le _ _
  have h3 : ∀ t : Fin d → ℝ, volume {y : Fin d → ℝ | y - t ∈ Ω} = volume Ω := by
    intro t
    have e : {y : Fin d → ℝ | y - t ∈ Ω} = (fun h => -t + h) ⁻¹' Ω := by
      ext y
      simp only [Set.mem_setOf_eq, Set.mem_preimage, neg_add_eq_sub]
    rw [e, measure_preimage_add]
  simp only [h3, Finset.sum_const, nsmul_eq_mul] at h2
  have hlt : volume (Set.univ : Set (Fin d → ℝ)) < ⊤ :=
    lt_of_le_of_lt (h1.trans h2)
      (ENNReal.mul_lt_top (ENNReal.natCast_ne_top _).lt_top hΩ)
  rw [vol_univ_pi d hd] at hlt
  exact lt_irrefl _ hlt

theorem main : Hypothesis → Result := by
  intro H d hd Ω hm hpos hfin hspec
  obtain ⟨T, hT⟩ := (H d hd Ω hm hpos hfin).1 hspec
  have hd0 : d ≠ 0 := by
    rcases hd with h | h <;> omega
  exact ⟨T, infinite_of_tile hd0 Ω hfin T hT,
    fun s hs t ht hst => pack_of_tile Ω T hT s t hs ht hst⟩
