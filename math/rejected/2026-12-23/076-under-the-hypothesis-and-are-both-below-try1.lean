-- @@ Hyp
/-- Shelah's open ℵ_ω problem: if ℵ_ω is a strong limit cardinal, then
2^(ℵ_ω) < ℵ_{ω₁}. Here ω is `Ordinal.omega0`, and ω₁ is the initial ordinal of ℵ₁. -/
def Hypothesis : Prop :=
  Cardinal.IsStrongLimit (Cardinal.aleph.{0} Ordinal.omega0.{0}) →
    (2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0}) <
      Cardinal.aleph.{0} (Cardinal.aleph.{0} 1).ord

-- @@ Stmt
/-- If ℵ_ω is a strong limit, then both the number of countable sequences in ℵ_ω
and the number of self-maps of ℵ_ω are smaller than ℵ_{ω₁}. -/
def Result : Prop :=
  Cardinal.IsStrongLimit (Cardinal.aleph.{0} Ordinal.omega0.{0}) →
    (Cardinal.aleph.{0} Ordinal.omega0.{0}) ^ Cardinal.aleph0.{0} <
        Cardinal.aleph.{0} (Cardinal.aleph.{0} 1).ord ∧
      (Cardinal.aleph.{0} Ordinal.omega0.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0}) <
        Cardinal.aleph.{0} (Cardinal.aleph.{0} 1).ord

-- @@ Proof
theorem pow_le_two_pow (a b : Cardinal.{0}) (ha : Cardinal.aleph0 ≤ a) (hba : b ≤ a)
    (hb0 : b ≠ 0) : a ^ b ≤ 2 ^ a := by
  have h1 : a ^ b ≤ (2 ^ a) ^ b := by
    first
      | exact Cardinal.power_le_power_right (Cardinal.cantor a).le
      | gcongr; exact (Cardinal.cantor a).le
  have h2 : ((2 : Cardinal.{0}) ^ a) ^ b = 2 ^ (a * b) := by
    rw [Cardinal.power_mul]
  have h3 : a * b = a := Cardinal.mul_eq_left ha hba hb0
  calc a ^ b ≤ (2 ^ a) ^ b := h1
    _ = 2 ^ (a * b) := h2
    _ = 2 ^ a := by rw [h3]

theorem main : Hypothesis → Result := by
  intro h hs
  have hlt := h hs
  have hA : Cardinal.aleph0.{0} ≤ Cardinal.aleph.{0} Ordinal.omega0.{0} :=
    Cardinal.aleph0_le_aleph _
  have hne : Cardinal.aleph.{0} Ordinal.omega0.{0} ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le Cardinal.aleph0_pos hA)
  refine ⟨?_, ?_⟩
  · exact lt_of_le_of_lt
      (pow_le_two_pow _ _ hA hA Cardinal.aleph0_ne_zero) hlt
  · exact lt_of_le_of_lt
      (pow_le_two_pow _ _ hA le_rfl hne) hlt
