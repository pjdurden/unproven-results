-- @@ Hyp
/-- Shelah's open ℵ_ω problem: if ℵ_ω is a strong limit cardinal, then
2^(ℵ_ω) < ℵ_{ω₁}. Here ω is `Ordinal.omega0`, and ω₁ is the initial ordinal of ℵ₁. -/
def Hypothesis : Prop :=
  Cardinal.IsStrongLimit (Cardinal.aleph.{0} Ordinal.omega0.{0}) →
    (2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0}) <
      Cardinal.aleph.{0} (Cardinal.aleph.{0} 1).ord

-- @@ Stmt
/-- If ℵ_ω is a strong limit, then every product of at most ℵ_ω cardinals,
each at most ℵ_ω, is strictly below ℵ_{ω₁}. -/
def Result : Prop :=
  Cardinal.IsStrongLimit (Cardinal.aleph.{0} Ordinal.omega0.{0}) →
    ∀ (ι : Type) (f : ι → Cardinal.{0}),
      Cardinal.mk ι ≤ Cardinal.aleph.{0} Ordinal.omega0.{0} →
      (∀ i, f i ≤ Cardinal.aleph.{0} Ordinal.omega0.{0}) →
      Cardinal.prod f < Cardinal.aleph.{0} (Cardinal.aleph.{0} 1).ord

-- @@ Proof
theorem main : Hypothesis → Result := by
  intro hH hs ι f hι hf
  have h0 : Cardinal.aleph0 ≤ Cardinal.aleph.{0} Ordinal.omega0.{0} :=
    Cardinal.aleph0_le_aleph _
  have hlt := hH hs
  generalize Cardinal.aleph.{0} Ordinal.omega0.{0} = κ at h0 hlt hι hf
  have hκne : κ ≠ 0 := (lt_of_lt_of_le Cardinal.aleph0_pos h0).ne'
  have h1 : Cardinal.prod f ≤ κ ^ Cardinal.mk ι := by
    calc Cardinal.prod f ≤ Cardinal.prod (fun _ : ι => κ) :=
          Cardinal.prod_le_prod _ _ hf
      _ = κ ^ Cardinal.mk ι := Cardinal.prod_const' ι κ
  have h2 : κ ^ Cardinal.mk ι ≤ κ ^ κ := Cardinal.power_le_power_left hκne hι
  have h3 : κ ^ κ ≤ ((2 : Cardinal.{0}) ^ κ) ^ κ :=
    Cardinal.power_le_power_right (Cardinal.cantor κ).le
  have h4 : ((2 : Cardinal.{0}) ^ κ) ^ κ = 2 ^ κ := by
    rw [← Cardinal.power_mul, Cardinal.mul_eq_self h0]
  exact lt_of_le_of_lt (h1.trans (h2.trans (h3.trans h4.le))) hlt
