-- @@ Hyp
/-- Shelah's open ℵ_ω problem: if ℵ_ω is a strong limit cardinal, then
2^(ℵ_ω) < ℵ_{ω₁}. Here ω is `Ordinal.omega0`, and ω₁ is the initial ordinal of ℵ₁. -/
def Hypothesis : Prop :=
  Cardinal.IsStrongLimit (Cardinal.aleph.{0} Ordinal.omega0.{0}) →
    (2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0}) <
      Cardinal.aleph.{0} (Cardinal.aleph.{0} 1).ord

-- @@ Stmt
/-- If ℵ_ω is a strong limit, then 2^(ℵ_ω) is a successor cardinal ℵ_{γ+1}
whose index γ is a countable ordinal with ω ≤ γ. -/
def Result : Prop :=
  Cardinal.IsStrongLimit (Cardinal.aleph.{0} Ordinal.omega0.{0}) →
    ∃ γ : Ordinal.{0}, Ordinal.omega0.{0} ≤ γ ∧ γ < (Cardinal.aleph.{0} 1).ord ∧
      (2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0}) = Cardinal.aleph.{0} (γ + 1)

-- @@ Proof
theorem two_pow_aleph_omega_cof :
    Cardinal.aleph.{0} Ordinal.omega0.{0} <
      ((2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0})).ord.cof := by
  have hκ0 : Cardinal.aleph0 ≤ Cardinal.aleph.{0} Ordinal.omega0.{0} :=
    Cardinal.aleph0_le_aleph _
  have hc : Cardinal.aleph0 ≤ (2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0}) :=
    hκ0.trans (Cardinal.cantor _).le
  have hk := Cardinal.lt_power_cof_ord hc
  by_contra hcon
  rw [not_lt] at hcon
  have hne : (2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0}) ≠ 0 :=
    (Cardinal.aleph0_pos.trans_le hc).ne'
  have h2 : ((2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0})) ^
        ((2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0})).ord.cof ≤
      ((2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0})) ^
        (Cardinal.aleph.{0} Ordinal.omega0.{0}) :=
    Cardinal.power_le_power_left hne hcon
  have h3 : ((2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0})) ^
        (Cardinal.aleph.{0} Ordinal.omega0.{0}) =
      (2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0}) := by
    rw [← Cardinal.power_mul, Cardinal.mul_eq_self hκ0]
  exact absurd (hk.trans_le (h2.trans h3.le)) (lt_irrefl _)

theorem main : Hypothesis → Result := by
  intro hH hsl
  have hlt := hH hsl
  have hcof := two_pow_aleph_omega_cof
  have hc : Cardinal.aleph0 ≤ (2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0}) :=
    (Cardinal.aleph0_le_aleph _).trans (Cardinal.cantor _).le
  obtain ⟨β, hβ⟩ := Cardinal.mem_range_aleph_iff.mpr hc
  have hβω₁ : β < (Cardinal.aleph.{0} 1).ord := by
    rw [← hβ] at hlt
    exact Cardinal.aleph_lt_aleph.mp hlt
  have hωβ : Ordinal.omega0.{0} < β := by
    have h : Cardinal.aleph.{0} Ordinal.omega0.{0} < Cardinal.aleph.{0} β := by
      rw [hβ]; exact Cardinal.cantor _
    exact Cardinal.aleph_lt_aleph.mp h
  rcases Ordinal.zero_or_succ_or_isSuccLimit β with h0 | ⟨γ, hγ⟩ | hlim
  · subst h0
    first
      | exact absurd hωβ (not_lt_of_le (Ordinal.zero_le _))
      | simp at hωβ
  · refine ⟨γ, ?_, ?_, ?_⟩
    · rw [← hγ] at hωβ
      exact Order.lt_succ_iff.mp hωβ
    · rw [← hγ] at hβω₁
      exact (Order.lt_succ γ).trans hβω₁
    · have e : γ + 1 = Order.succ γ := by
        first
          | exact (Order.succ_eq_add_one γ).symm
          | exact (Ordinal.add_one_eq_succ γ)
          | rfl
          | simp
      rw [e, hγ, hβ]
  · exfalso
    have h1 : ((2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0})).ord.cof =
        β.cof := by
      rw [← hβ, Cardinal.ord_aleph]
      first
        | exact Ordinal.cof_omega hlim
        | exact Cardinal.cof_omega hlim
    have h2 : β.card < Cardinal.aleph.{0} 1 := by
      rw [Cardinal.ord_aleph] at hβω₁
      first
        | exact Ordinal.lt_omega_iff_card_lt.mp hβω₁
        | exact Cardinal.lt_omega_iff_card_lt.mp hβω₁
    have h3 : Cardinal.aleph.{0} 1 ≤ Cardinal.aleph.{0} Ordinal.omega0.{0} :=
      Cardinal.aleph_le_aleph.mpr Ordinal.one_lt_omega0.le
    have h4 := (Ordinal.cof_le_card β).trans_lt (h2.trans_le h3)
    rw [h1] at hcof
    exact absurd (hcof.trans h4) (lt_irrefl _)
