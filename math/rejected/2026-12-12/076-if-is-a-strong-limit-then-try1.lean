-- @@ Hyp
/-- Shelah's open ℵ_ω problem: if ℵ_ω is a strong limit cardinal, then
2^(ℵ_ω) < ℵ_{ω₁}. Here ω is `Ordinal.omega0`, and ω₁ is the initial ordinal of ℵ₁. -/
def Hypothesis : Prop :=
  Cardinal.IsStrongLimit (Cardinal.aleph.{0} Ordinal.omega0.{0}) →
    (2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0}) <
      Cardinal.aleph.{0} (Cardinal.aleph.{0} 1).ord

-- @@ Stmt
/-- If ℵ_ω is a strong limit cardinal, then the countable power ℵ_ω^ℵ₀
(the number of countable sequences from a set of size ℵ_ω) is below ℵ_{ω₁}. -/
def Result : Prop :=
  Cardinal.IsStrongLimit (Cardinal.aleph.{0} Ordinal.omega0.{0}) →
    Cardinal.aleph.{0} Ordinal.omega0.{0} ^ Cardinal.aleph0.{0} <
      Cardinal.aleph.{0} (Cardinal.aleph.{0} 1).ord

-- @@ Proof
/-- For an infinite cardinal κ, the countable power κ^ℵ₀ is at most 2^κ. -/
lemma pow_aleph0_le_two_pow (κ : Cardinal.{0}) (h0 : Cardinal.aleph0.{0} ≤ κ) :
    κ ^ Cardinal.aleph0.{0} ≤ (2 : Cardinal.{0}) ^ κ := by
  calc κ ^ Cardinal.aleph0.{0}
      ≤ ((2 : Cardinal.{0}) ^ κ) ^ Cardinal.aleph0.{0} :=
        Cardinal.power_le_power_right (Cardinal.cantor κ).le
    _ = (2 : Cardinal.{0}) ^ (κ * Cardinal.aleph0.{0}) := (Cardinal.power_mul).symm
    _ = (2 : Cardinal.{0}) ^ κ := by
        rw [Cardinal.mul_eq_left h0 h0 Cardinal.aleph0_ne_zero]

theorem main : Hypothesis → Result := by
  intro h
  unfold Hypothesis at h
  unfold Result
  intro hs
  have hlt := h hs
  have h0 : Cardinal.aleph0.{0} ≤ Cardinal.aleph.{0} Ordinal.omega0.{0} :=
    Cardinal.aleph0_le_aleph _
  exact lt_of_le_of_lt
    (pow_aleph0_le_two_pow (Cardinal.aleph.{0} Ordinal.omega0.{0}) h0) hlt
