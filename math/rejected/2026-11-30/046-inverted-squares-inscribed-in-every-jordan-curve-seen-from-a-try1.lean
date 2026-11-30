-- @@ Hyp
/-- A Jordan curve in the Euclidean plane (identified with `ℂ`): the image of the
unit circle under a continuous injective map. -/
def IsJordanCurve (J : Set ℂ) : Prop :=
  ∃ γ : Circle → ℂ, Continuous γ ∧ Function.Injective γ ∧ Set.range γ = J

/-- `a, b, c, d` are the vertices, in counterclockwise order, of a nondegenerate square:
the side vector `b - a` is nonzero, and the other vertices are obtained from it by
rotation by a quarter turn. Every nondegenerate square in the plane arises this way. -/
def IsSquare4 (a b c d : ℂ) : Prop :=
  a ≠ b ∧ d - a = Complex.I * (b - a) ∧ c - b = Complex.I * (b - a)

/-- Inscribed square conjecture (Toeplitz): every Jordan curve in the plane contains
the four vertices of some nondegenerate square. -/
def Hypothesis : Prop :=
  ∀ J : Set ℂ, IsJordanCurve J →
    ∃ a ∈ J, ∃ b ∈ J, ∃ c ∈ J, ∃ d ∈ J, IsSquare4 a b c d

-- @@ Stmt
/-- For every Jordan curve `J` and every point `p` off `J`, the curve contains four points
whose images under `z ↦ (z - p)⁻¹` form a nondegenerate square. -/
def Result : Prop :=
  ∀ J : Set ℂ, IsJordanCurve J → ∀ p : ℂ, p ∉ J →
    ∃ a ∈ J, ∃ b ∈ J, ∃ c ∈ J, ∃ d ∈ J,
      IsSquare4 (a - p)⁻¹ (b - p)⁻¹ (c - p)⁻¹ (d - p)⁻¹

-- @@ Proof
theorem jordan_inv (J : Set ℂ) (hJ : IsJordanCurve J) (q : ℂ) (hq : q ∉ J) :
    IsJordanCurve ((fun z => (z - q)⁻¹) '' J) := by
  obtain ⟨γ, hc, hi, hr⟩ := hJ
  refine ⟨fun x => (γ x - q)⁻¹, ?_, ?_, ?_⟩
  · refine (hc.sub continuous_const).inv₀ ?_
    intro x hx
    apply hq
    rw [← hr]
    exact ⟨x, sub_eq_zero.mp hx⟩
  · intro x y hxy
    exact hi (by simpa using hxy)
  · subst hr
    first
      | (rw [← Set.range_comp]; rfl)
      | (ext z; simp)

theorem main : Hypothesis → Result := by
  intro H J hJ p hp
  obtain ⟨a', ⟨a, ha, rfl⟩, b', ⟨b, hb, rfl⟩, c', ⟨c, hc, rfl⟩, d', ⟨d, hd, rfl⟩, hsq⟩ :=
    H _ (jordan_inv J hJ p hp)
  exact ⟨a, ha, b, hb, c, hc, d, hd, hsq⟩

theorem reverse : Result → Hypothesis := by
  intro R J hJ
  obtain ⟨γ, hc, hi, hr⟩ := id hJ
  have hK : IsCompact J := hr ▸ isCompact_range hc
  obtain ⟨q, hq⟩ : ∃ q, q ∉ J := by
    by_contra h
    push_neg at h
    have hU : J = Set.univ := Set.eq_univ_of_forall h
    rw [hU] at hK
    exact noncompact_univ ℂ hK
  have hJ' := jordan_inv J hJ q hq
  have h0 : (0 : ℂ) ∉ (fun z => (z - q)⁻¹) '' J := by
    rintro ⟨z, hz, hz0⟩
    simp only [inv_eq_zero, sub_eq_zero] at hz0
    rw [hz0] at hz
    exact hq hz
  obtain ⟨a', ⟨a, ha, rfl⟩, b', ⟨b, hb, rfl⟩, c', ⟨c, hc', rfl⟩, d', ⟨d, hd, rfl⟩, hsq⟩ :=
    R _ hJ' 0 h0
  refine ⟨a, ha, b, hb, c, hc', d, hd, ?_⟩
  simp only [IsSquare4, sub_zero, inv_inv] at hsq
  obtain ⟨h1, h2, h3⟩ := hsq
  refine ⟨fun h => h1 (by rw [h]), ?_, ?_⟩
  · rw [show d - a = (d - q) - (a - q) by ring, h2]; ring
  · rw [show c - b = (c - q) - (b - q) by ring, h3]; ring
