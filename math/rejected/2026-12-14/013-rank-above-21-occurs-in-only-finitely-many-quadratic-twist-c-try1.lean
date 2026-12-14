-- @@ Hyp
/-- The Mordell–Weil rank of a Weierstrass curve over `ℚ`, i.e. the `ℤ`-rank of the group
of rational points (including the point at infinity), as a cardinal. -/
def mwRank (W : WeierstrassCurve ℚ) : Cardinal :=
  Module.rank ℤ W.toAffine.Point

/-- Only finitely many elliptic curves over `ℚ`, up to `ℚ`-isomorphism (admissible change
of variables), have rank greater than 21. -/
def Hypothesis : Prop :=
  ∃ S : Finset (WeierstrassCurve ℚ),
    ∀ W : WeierstrassCurve ℚ, W.IsElliptic → (21 : Cardinal) < mwRank W →
      ∃ E ∈ S, ∃ C : WeierstrassCurve.VariableChange ℚ, W = C • E

-- @@ Stmt
/-- The quadratic twist by `d` of the short Weierstrass curve `y² = x³ + a x + b`,
namely `y² = x³ + a d² x + b d³`. -/
def twist (a b d : ℚ) : WeierstrassCurve ℚ :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := a * d ^ 2, a₆ := b * d ^ 3 }

/-- For a curve `y² = x³ + a x + b` with `j ≠ 0, 1728`, the twists of rank greater than 21
lie in finitely many square classes of `ℚ*`. -/
def Result : Prop :=
  ∀ a b : ℚ, a ≠ 0 → b ≠ 0 → 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
    ∃ T : Finset ℚ, ∀ d : ℚ, d ≠ 0 → (21 : Cardinal) < mwRank (twist a b d) →
      ∃ t ∈ T, ∃ v : ℚ, d = t * v ^ 2

-- @@ Proof
lemma twist_c₄ (a b d : ℚ) : (twist a b d).c₄ = -48 * a * d ^ 2 := by
  simp only [twist, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  ring

lemma twist_c₆ (a b d : ℚ) : (twist a b d).c₆ = -864 * b * d ^ 3 := by
  simp only [twist, WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆]
  ring

lemma twist_Δ (a b d : ℚ) :
    (twist a b d).Δ = -16 * (4 * a ^ 3 + 27 * b ^ 2) * d ^ 6 := by
  simp only [twist, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

lemma twist_isElliptic (a b d : ℚ) (hab : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (hd : d ≠ 0) :
    (twist a b d).IsElliptic :=
  ⟨by
    rw [twist_Δ]
    exact isUnit_iff_ne_zero.mpr
      (mul_ne_zero (mul_ne_zero (by norm_num) hab) (pow_ne_zero 6 hd))⟩

lemma twist_sq (a b d e : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0)
    (C : WeierstrassCurve.VariableChange ℚ) (h : twist a b d = C • twist a b e) :
    ∃ v : ℚ, d = e * v ^ 2 := by
  have h4 : (twist a b d).c₄ = ((C.u⁻¹ : ℚˣ) : ℚ) ^ 4 * (twist a b e).c₄ := by
    rw [h, WeierstrassCurve.variableChange_c₄]
    all_goals first | rfl | (simp; done) | (push_cast; ring) | norm_cast
  have h6 : (twist a b d).c₆ = ((C.u⁻¹ : ℚˣ) : ℚ) ^ 6 * (twist a b e).c₆ := by
    rw [h, WeierstrassCurve.variableChange_c₆]
    all_goals first | rfl | (simp; done) | (push_cast; ring) | norm_cast
  rw [twist_c₄, twist_c₄] at h4
  rw [twist_c₆, twist_c₆] at h6
  generalize ((C.u⁻¹ : ℚˣ) : ℚ) = v at h4 h6
  have h4' : d ^ 2 = v ^ 4 * e ^ 2 := by
    have h48 : (-48 * a) ≠ 0 := mul_ne_zero (by norm_num) ha
    apply mul_left_cancel₀ h48
    linear_combination h4
  have h6' : d ^ 3 = v ^ 6 * e ^ 3 := by
    have h864 : (-864 * b) ≠ 0 := mul_ne_zero (by norm_num) hb
    apply mul_left_cancel₀ h864
    linear_combination h6
  refine ⟨v, mul_right_cancel₀ (pow_ne_zero 2 hd) ?_⟩
  linear_combination h6' - e * v ^ 2 * h4'

theorem main : Hypothesis → Result := by
  intro hyp a b ha hb hab
  classical
  obtain ⟨S, hS⟩ := hyp
  refine ⟨S.image (fun E => if h : (∃ e : ℚ, ∃ C : WeierstrassCurve.VariableChange ℚ,
      twist a b e = C • E) then h.choose else 0), ?_⟩
  intro d hd hrank
  obtain ⟨E, hE, C, hC⟩ := hS (twist a b d) (twist_isElliptic a b d hab hd) hrank
  have hP : ∃ e : ℚ, ∃ C : WeierstrassCurve.VariableChange ℚ, twist a b e = C • E :=
    ⟨d, C, hC⟩
  obtain ⟨C', hC'⟩ := hP.choose_spec
  have key : twist a b d = (C * C'⁻¹) • twist a b hP.choose := by
    rw [hC', smul_smul, inv_mul_cancel_right, hC]
  obtain ⟨v, hv⟩ := twist_sq a b d hP.choose ha hb hd (C * C'⁻¹) key
  exact ⟨hP.choose, Finset.mem_image.mpr ⟨E, hE, dif_pos hP⟩, v, hv⟩
