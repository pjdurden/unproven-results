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
/-- The quadratic twist `y² = x³ + a d² x + b d³` of `y² = x³ + a x + b` by `d`. -/
def twist (a b d : ℚ) : WeierstrassCurve ℚ :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := a * d ^ 2, a₆ := b * d ^ 3 }

def Result : Prop :=
  ∀ a b : ℚ, a ≠ 0 → b ≠ 0 → 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
    ∃ T : Finset ℚ, ∀ d : ℚ, d ≠ 0 → (21 : Cardinal) < mwRank (twist a b d) →
      ∃ t ∈ T, ∃ q : ℚ, d = t * q ^ 2

-- @@ Proof
lemma twist_c₄ (a b d : ℚ) : (twist a b d).c₄ = -48 * a * d ^ 2 := by
  simp only [twist, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  ring

lemma twist_c₆ (a b d : ℚ) : (twist a b d).c₆ = -864 * b * d ^ 3 := by
  simp only [twist, WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆]
  ring

lemma twist_Δ (a b d : ℚ) : (twist a b d).Δ = -16 * (4 * a ^ 3 + 27 * b ^ 2) * d ^ 6 := by
  simp only [twist, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

lemma twist_isElliptic {a b d : ℚ} (h : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (hd : d ≠ 0) :
    (twist a b d).IsElliptic :=
  ⟨by
    rw [twist_Δ, isUnit_iff_ne_zero]
    exact mul_ne_zero (mul_ne_zero (by norm_num) h) (pow_ne_zero _ hd)⟩

lemma twist_sq_class {a b d d0 : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hd0 : d0 ≠ 0)
    {C : WeierstrassCurve.VariableChange ℚ} (h : twist a b d = C • twist a b d0) :
    ∃ q : ℚ, d = d0 * q ^ 2 := by
  have h4 := congrArg WeierstrassCurve.c₄ h
  have h6 := congrArg WeierstrassCurve.c₆ h
  rw [WeierstrassCurve.variableChange_c₄, twist_c₄ a b d, twist_c₄ a b d0] at h4
  rw [WeierstrassCurve.variableChange_c₆, twist_c₆ a b d, twist_c₆ a b d0] at h6
  try simp only [Units.val_pow_eq_pow_val] at h4 h6
  have hv0 : ((C.u⁻¹ : ℚˣ) : ℚ) ≠ 0 := Units.ne_zero _
  generalize ((C.u⁻¹ : ℚˣ) : ℚ) = v at h4 h6 hv0
  have e4 : d ^ 2 = v ^ 4 * d0 ^ 2 := by
    have hh : a * (d ^ 2 - v ^ 4 * d0 ^ 2) = 0 := by
      linear_combination (-1 / 48 : ℚ) * h4
    rcases mul_eq_zero.mp hh with h' | h'
    · exact absurd h' ha
    · linear_combination h'
  have e6 : d ^ 3 = v ^ 6 * d0 ^ 3 := by
    have hh : b * (d ^ 3 - v ^ 6 * d0 ^ 3) = 0 := by
      linear_combination (-1 / 864 : ℚ) * h6
    rcases mul_eq_zero.mp hh with h' | h'
    · exact absurd h' hb
    · linear_combination h'
  have hz : v ^ 4 * d0 ^ 2 * (d - v ^ 2 * d0) = 0 := by
    linear_combination (-d) * e4 + e6
  have hne : v ^ 4 * d0 ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero _ hv0) (pow_ne_zero _ hd0)
  have hl := (mul_eq_zero.mp hz).resolve_left hne
  exact ⟨v, by linear_combination hl⟩

theorem main : Hypothesis → Result := by
  rintro ⟨S, hS⟩ a b ha hb hdisc
  classical
  let f : WeierstrassCurve ℚ → ℚ := fun E =>
    if h : ∃ d : ℚ, d ≠ 0 ∧ ∃ C : WeierstrassCurve.VariableChange ℚ, twist a b d = C • E
    then h.choose else 0
  refine ⟨S.image f, ?_⟩
  intro d hd hrank
  obtain ⟨E, hE, C, hC⟩ := hS (twist a b d) (twist_isElliptic hdisc hd) hrank
  have hex : ∃ d : ℚ, d ≠ 0 ∧ ∃ C : WeierstrassCurve.VariableChange ℚ,
      twist a b d = C • E := ⟨d, hd, C, hC⟩
  have hfE : f E = hex.choose := dif_pos hex
  obtain ⟨hd0, C0, hC0⟩ := hex.choose_spec
  refine ⟨f E, Finset.mem_image_of_mem f hE, ?_⟩
  rw [hfE]
  have key : twist a b d = (C * C0⁻¹) • twist a b hex.choose := by
    rw [hC0, smul_smul, inv_mul_cancel_right]
    exact hC
  exact twist_sq_class ha hb hd0 key
