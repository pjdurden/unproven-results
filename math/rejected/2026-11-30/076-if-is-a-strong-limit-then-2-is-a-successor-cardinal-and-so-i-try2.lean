-- @@ Hyp
/-- Shelah's open ℵ_ω problem: if ℵ_ω is a strong limit cardinal, then
2^(ℵ_ω) < ℵ_{ω₁}. Here ω is `Ordinal.omega0`, and ω₁ is the initial ordinal of ℵ₁. -/
def Hypothesis : Prop :=
  Cardinal.IsStrongLimit (Cardinal.aleph.{0} Ordinal.omega0.{0}) →
    (2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0}) <
      Cardinal.aleph.{0} (Cardinal.aleph.{0} 1).ord

-- @@ Stmt
/-- If ℵ_ω is a strong limit, then 2^(ℵ_ω) is the successor of an infinite cardinal,
and in particular it is a regular cardinal. -/
def Result : Prop :=
  Cardinal.IsStrongLimit (Cardinal.aleph.{0} Ordinal.omega0.{0}) →
    ∃ κ : Cardinal.{0}, Cardinal.aleph0 ≤ κ ∧
      (2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0}) = Order.succ κ ∧
      Cardinal.IsRegular ((2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0}))

-- @@ Proof
theorem two_pow_aleph_omega_succ
    (hH : (2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0}) <
      Cardinal.aleph.{0} (Cardinal.aleph.{0} 1).ord) :
    ∃ β : Ordinal.{0},
      (2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0}) =
        Cardinal.aleph.{0} (β + 1) := by
  set L := Cardinal.aleph.{0} Ordinal.omega0.{0} with hL
  have h1 : Cardinal.aleph0 ≤ L := Cardinal.aleph0_le_aleph _
  have hcant : L < 2 ^ L := Cardinal.cantor L
  have hc : Cardinal.aleph0 ≤ 2 ^ L := le_trans h1 hcant.le
  obtain ⟨γ, hγ⟩ := Cardinal.mem_range_aleph_iff.mpr hc
  have hγlt : γ < (Cardinal.aleph.{0} 1).ord := by
    rw [← hγ] at hH
    first
    | exact Cardinal.aleph_lt_aleph.mp hH
    | exact Cardinal.aleph.lt_iff_lt.mp hH
    | exact Cardinal.aleph_strictMono.lt_iff_lt.mp hH
  have h12 : (1 : Cardinal.{0}) < 2 := by
    first
    | exact one_lt_two
    | exact Cardinal.one_lt_two
    | norm_num
  have hK : L < (Cardinal.ord (2 ^ L)).cof := Cardinal.lt_cof_ord_power h1 h12
  have hcard : γ.card ≤ Cardinal.aleph0 := by
    have h := Cardinal.lt_ord.mp hγlt
    have e1 : Cardinal.aleph.{0} 1 = Order.succ Cardinal.aleph0 := by
      first
      | exact Cardinal.succ_aleph0.symm
      | simp
    rw [e1] at h
    exact Order.lt_succ_iff.mp h
  rcases Ordinal.zero_or_succ_or_isSuccLimit γ with hz | ⟨β, hβ⟩ | hlim
  · exfalso
    rw [hz] at hγ
    have e0 : Cardinal.aleph.{0} 0 = Cardinal.aleph0 := by
      first
      | exact Cardinal.aleph_zero
      | simp
    rw [e0] at hγ
    rw [← hγ] at hcant
    exact lt_irrefl _ (lt_of_le_of_lt h1 hcant)
  · refine ⟨β, ?_⟩
    rw [← hγ, ← hβ]
    first
    | exact congrArg Cardinal.aleph (Order.succ_eq_add_one β)
    | rw [Order.succ_eq_add_one]
    | rw [Ordinal.add_one_eq_succ]
    | simp
  · exfalso
    have e : (Cardinal.aleph.{0} γ).ord.cof = γ.cof := by
      first
      | exact Ordinal.cof_omega hlim
      | rw [Cardinal.ord_aleph]; exact Ordinal.cof_omega hlim
      | exact Ordinal.cof_omega hlim.isLimit
      | rw [Cardinal.ord_aleph]; exact Ordinal.cof_omega hlim.isLimit
      | exact Cardinal.cof_ord_aleph hlim
      | simp [Cardinal.ord_aleph, Ordinal.cof_omega hlim]
      | simp [hlim]
    rw [← hγ, e] at hK
    exact lt_irrefl _
      (lt_of_lt_of_le hK ((Ordinal.cof_le_card γ).trans (hcard.trans h1)))

theorem main : Hypothesis → Result := by
  intro hH hSL
  obtain ⟨β, hβ⟩ := two_pow_aleph_omega_succ (hH hSL)
  have e : (2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0}) =
      Order.succ (Cardinal.aleph.{0} β) := by
    rw [hβ, Cardinal.succ_aleph]
  refine ⟨Cardinal.aleph.{0} β, Cardinal.aleph0_le_aleph β, e, ?_⟩
  rw [hβ]
  exact Cardinal.isRegular_aleph_add_one β
