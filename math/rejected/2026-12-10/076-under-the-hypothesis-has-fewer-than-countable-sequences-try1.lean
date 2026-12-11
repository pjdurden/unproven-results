-- @@ Hyp
/-- Shelah's open ℵ_ω problem: if ℵ_ω is a strong limit cardinal, then
2^(ℵ_ω) < ℵ_{ω₁}. Here ω is `Ordinal.omega0`, and ω₁ is the initial ordinal of ℵ₁. -/
def Hypothesis : Prop :=
  Cardinal.IsStrongLimit (Cardinal.aleph.{0} Ordinal.omega0.{0}) →
    (2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0}) <
      Cardinal.aleph.{0} (Cardinal.aleph.{0} 1).ord

-- @@ Stmt
/-- If ℵ_ω is a strong limit, the number of countable sequences from ℵ_ω,
namely ℵ_ω ^ ℵ₀, is below ℵ_{ω₁}. -/
def Result : Prop :=
  Cardinal.IsStrongLimit (Cardinal.aleph.{0} Ordinal.omega0.{0}) →
    (Cardinal.aleph.{0} Ordinal.omega0.{0}) ^ Cardinal.aleph0.{0} <
      Cardinal.aleph.{0} (Cardinal.aleph.{0} 1).ord

-- @@ Proof
theorem aleph_omega_ge_aleph0 :
    Cardinal.aleph0.{0} ≤ Cardinal.aleph.{0} Ordinal.omega0.{0} := by
  first
    | exact Cardinal.aleph0_le_aleph _
    | simp

theorem aleph_omega_le_two_pow :
    Cardinal.aleph.{0} Ordinal.omega0.{0} ≤
      (2 : Cardinal.{0}) ^ Cardinal.aleph.{0} Ordinal.omega0.{0} :=
  le_of_lt (Cardinal.cantor _)

theorem two_pow_aleph_omega_pow_aleph0 :
    ((2 : Cardinal.{0}) ^ Cardinal.aleph.{0} Ordinal.omega0.{0}) ^ Cardinal.aleph0.{0} =
      (2 : Cardinal.{0}) ^ Cardinal.aleph.{0} Ordinal.omega0.{0} := by
  rw [← Cardinal.power_mul, Cardinal.mul_aleph0_eq aleph_omega_ge_aleph0]

theorem aleph_omega_pow_le :
    (Cardinal.aleph.{0} Ordinal.omega0.{0}) ^ Cardinal.aleph0.{0} ≤
      ((2 : Cardinal.{0}) ^ Cardinal.aleph.{0} Ordinal.omega0.{0}) ^ Cardinal.aleph0.{0} := by
  first
    | exact Cardinal.power_le_power_right aleph_omega_le_two_pow
    | gcongr
    | exact Cardinal.power_le_power_right (le_of_lt (Cardinal.cantor _))

theorem main : Hypothesis → Result := by
  intro hyp hs
  have h2 := hyp hs
  have h3 := aleph_omega_pow_le
  rw [two_pow_aleph_omega_pow_aleph0] at h3
  exact lt_of_le_of_lt h3 h2
