-- @@ Hyp
/-- Shelah's open ℵ_ω problem: if ℵ_ω is a strong limit cardinal, then
2^(ℵ_ω) < ℵ_{ω₁}. Here ω is `Ordinal.omega0`, and ω₁ is the initial ordinal of ℵ₁. -/
def Hypothesis : Prop :=
  Cardinal.IsStrongLimit (Cardinal.aleph.{0} Ordinal.omega0.{0}) →
    (2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0}) <
      Cardinal.aleph.{0} (Cardinal.aleph.{0} 1).ord

-- @@ Stmt
def Result : Prop :=
  Cardinal.IsStrongLimit (Cardinal.aleph.{0} Ordinal.omega0.{0}) →
    Cardinal.aleph.{0} Ordinal.omega0.{0} ^ Cardinal.aleph.{0} 1 <
      Cardinal.aleph.{0} (Cardinal.aleph.{0} 1).ord

-- @@ Proof
theorem aleph_omega_pow_aleph_one_le :
    Cardinal.aleph.{0} Ordinal.omega0.{0} ^ Cardinal.aleph.{0} 1 ≤
      (2 : Cardinal.{0}) ^ Cardinal.aleph.{0} Ordinal.omega0.{0} := by
  have h0 : Cardinal.aleph0 ≤ Cardinal.aleph.{0} Ordinal.omega0.{0} :=
    Cardinal.aleph0_le_aleph _
  have h1 : Cardinal.aleph0 ≤ Cardinal.aleph.{0} 1 := Cardinal.aleph0_le_aleph _
  have h1a : Cardinal.aleph.{0} 1 ≤ Cardinal.aleph.{0} Ordinal.omega0.{0} :=
    Cardinal.aleph_le_aleph.mpr Ordinal.one_lt_omega0.le
  have hmul : Cardinal.aleph.{0} Ordinal.omega0.{0} * Cardinal.aleph.{0} 1 =
      Cardinal.aleph.{0} Ordinal.omega0.{0} := by
    rw [Cardinal.mul_eq_max h0 h1, max_eq_left h1a]
  calc Cardinal.aleph.{0} Ordinal.omega0.{0} ^ Cardinal.aleph.{0} 1
      ≤ ((2 : Cardinal.{0}) ^ Cardinal.aleph.{0} Ordinal.omega0.{0}) ^
          Cardinal.aleph.{0} 1 :=
        Cardinal.power_le_power_right (Cardinal.cantor _).le
    _ = (2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0} *
          Cardinal.aleph.{0} 1) := (Cardinal.power_mul).symm
    _ = (2 : Cardinal.{0}) ^ Cardinal.aleph.{0} Ordinal.omega0.{0} := by
        rw [hmul]

theorem main : Hypothesis → Result := by
  intro h hs
  exact lt_of_le_of_lt aleph_omega_pow_aleph_one_le (h hs)
