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
/-- The Mordell curve `y² = x³ + d`. -/
def mordell (d : ℚ) : WeierstrassCurve ℚ :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := 0, a₆ := d }

/-- Mordell curves `y² = x³ + d` of rank greater than 21 lie in finitely many classes of `d`
modulo sixth powers. -/
def Result : Prop :=
  ∃ T : Finset ℚ, ∀ d : ℚ, d ≠ 0 → (21 : Cardinal) < mwRank (mordell d) →
    ∃ e ∈ T, ∃ u : ℚ, u ≠ 0 ∧ d = u ^ 6 * e

-- @@ Proof
lemma mordell_Δ (d : ℚ) : (mordell d).Δ = -432 * d ^ 2 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, mordell]
  ring

lemma mordell_c₆ (d : ℚ) : (mordell d).c₆ = -864 * d := by
  simp only [WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, mordell]
  ring

lemma mordell_isElliptic {d : ℚ} (hd : d ≠ 0) : (mordell d).IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr (by
    rw [mordell_Δ]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hd))⟩

theorem main : Hypothesis → Result := by
  rintro ⟨S, hS⟩
  refine ⟨S.image (fun E => -E.c₆ / 864), ?_⟩
  intro d hd hr
  haveI := mordell_isElliptic hd
  obtain ⟨E, hE, C, hC⟩ := hS (mordell d) this hr
  have h6 := congrArg WeierstrassCurve.c₆ hC
  rw [WeierstrassCurve.variableChange_c₆, mordell_c₆] at h6
  try simp only [Units.val_inv_eq_inv_val] at h6
  refine ⟨-E.c₆ / 864, Finset.mem_image_of_mem _ hE, ((C.u : ℚ))⁻¹,
    inv_ne_zero (Units.ne_zero _), ?_⟩
  linear_combination (-1 / 864 : ℚ) * h6
