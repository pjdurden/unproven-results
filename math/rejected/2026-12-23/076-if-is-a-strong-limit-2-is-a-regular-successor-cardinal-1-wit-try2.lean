-- @@ Hyp
/-- Shelah's open ℵ_ω problem: if ℵ_ω is a strong limit cardinal, then
2^(ℵ_ω) < ℵ_{ω₁}. Here ω is `Ordinal.omega0`, and ω₁ is the initial ordinal of ℵ₁. -/
def Hypothesis : Prop :=
  Cardinal.IsStrongLimit (Cardinal.aleph.{0} Ordinal.omega0.{0}) →
    (2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0}) <
      Cardinal.aleph.{0} (Cardinal.aleph.{0} 1).ord

-- @@ Stmt
/-- If ℵ_ω is a strong limit, then 2^(ℵ_ω) is a regular cardinal and equals
ℵ_{α+1} for some countable ordinal α ≥ ω. -/
def Result : Prop :=
  Cardinal.IsStrongLimit (Cardinal.aleph.{0} Ordinal.omega0.{0}) →
    Cardinal.IsRegular ((2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0})) ∧
    ∃ α : Ordinal.{0}, Ordinal.omega0 ≤ α ∧ α < (Cardinal.aleph.{0} 1).ord ∧
      (2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0}) = Cardinal.aleph.{0} (α + 1)

-- @@ Proof
theorem two_pow_ne_limit_countable {β : Ordinal.{0}}
    (hβ : Order.IsSuccLimit β) (hβc : β < (Cardinal.aleph.{0} 1).ord) :
    (2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0}) ≠ Cardinal.aleph.{0} β := by
  intro h
  have hκ : Cardinal.aleph0 ≤ Cardinal.aleph.{0} Ordinal.omega0.{0} :=
    Cardinal.aleph0_le_aleph _
  obtain ⟨c, hc⟩ : ∃ c : Cardinal.{0},
      c = (2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0}) := ⟨_, rfl⟩
  rw [← hc] at h
  have hc0 : Cardinal.aleph0 ≤ c := by
    rw [hc]; exact hκ.trans (Cardinal.cantor _).le
  have hcne : c ≠ 0 := (lt_of_lt_of_le Cardinal.aleph0_pos hc0).ne'
  have hcof : c.ord.cof ≤ Cardinal.aleph0 := by
    rw [h, Cardinal.ord_aleph, Ordinal.cof_omega hβ]
    have h1 : β.card < Cardinal.aleph.{0} 1 := Cardinal.lt_ord.mp hβc
    have h2 : β.card ≤ Cardinal.aleph0 := Cardinal.lt_aleph_one_iff.mp h1
    exact (Ordinal.cof_le_card β).trans h2
  have hlt := Cardinal.lt_power_cof_ord hc0
  have hpow : c ^ Cardinal.aleph0 = c := by
    rw [hc, ← Cardinal.power_mul, Cardinal.mul_eq_left hκ hκ Cardinal.aleph0_ne_zero]
  have hle : c ^ c.ord.cof ≤ c := by
    calc c ^ c.ord.cof ≤ c ^ Cardinal.aleph0 := Cardinal.power_le_power_left hcne hcof
      _ = c := hpow
  exact absurd (hlt.trans_le hle) (lt_irrefl _)

theorem main : Hypothesis → Result := by
  intro hyp hsl
  have hlt := hyp hsl
  have hκ : Cardinal.aleph0 ≤ Cardinal.aleph.{0} Ordinal.omega0.{0} :=
    Cardinal.aleph0_le_aleph _
  have hκc := Cardinal.cantor (Cardinal.aleph.{0} Ordinal.omega0.{0})
  have hc0 : Cardinal.aleph0 ≤ (2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0}) :=
    hκ.trans hκc.le
  obtain ⟨β, hβ⟩ := Cardinal.mem_range_aleph_iff.mpr hc0
  rw [← hβ] at hlt hκc ⊢
  have hβ1 : β < (Cardinal.aleph.{0} 1).ord := by
    by_contra hcon
    rw [not_lt] at hcon
    exact absurd hlt (not_lt.mpr (Cardinal.aleph_le_aleph.mpr hcon))
  have hωβ : Ordinal.omega0 < β := by
    by_contra hcon
    rw [not_lt] at hcon
    exact absurd hκc (not_lt.mpr (Cardinal.aleph_le_aleph.mpr hcon))
  rcases Ordinal.zero_or_succ_or_isSuccLimit β with h0 | ⟨α, rfl⟩ | hlim
  · subst h0
    simp at hωβ
  · have hαβ : α < Order.succ α := Order.lt_succ α
    have hωα : Ordinal.omega0 ≤ α := Order.lt_succ_iff.mp hωβ
    have key : Order.succ α = α + 1 := Order.succ_eq_add_one α
    rw [key] at hβ1 hαβ
    rw [key]
    exact ⟨Cardinal.isRegular_aleph_add_one α, α, hωα, hαβ.trans hβ1, rfl⟩
  · exact absurd hβ.symm (two_pow_ne_limit_countable hlim hβ1)
