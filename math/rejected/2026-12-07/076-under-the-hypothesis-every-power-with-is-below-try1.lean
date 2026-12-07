-- @@ Hyp
/-- Shelah's open ℵ_ω problem: if ℵ_ω is a strong limit cardinal, then
2^(ℵ_ω) < ℵ_{ω₁}. Here ω is `Ordinal.omega0`, and ω₁ is the initial ordinal of ℵ₁. -/
def Hypothesis : Prop :=
  Cardinal.IsStrongLimit (Cardinal.aleph.{0} Ordinal.omega0.{0}) →
    (2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0}) <
      Cardinal.aleph.{0} (Cardinal.aleph.{0} 1).ord

-- @@ Stmt
/-- If ℵ_ω is a strong limit, every power κ^μ with κ, μ ≤ ℵ_ω is below ℵ_{ω₁}. -/
def Result : Prop :=
  Cardinal.IsStrongLimit (Cardinal.aleph.{0} Ordinal.omega0.{0}) →
    ∀ κ μ : Cardinal.{0},
      κ ≤ Cardinal.aleph.{0} Ordinal.omega0.{0} →
      μ ≤ Cardinal.aleph.{0} Ordinal.omega0.{0} →
        κ ^ μ < Cardinal.aleph.{0} (Cardinal.aleph.{0} 1).ord

-- @@ Proof
theorem pow_le_two_pow_aleph_omega (κ μ : Cardinal.{0})
    (hκ : κ ≤ Cardinal.aleph.{0} Ordinal.omega0.{0})
    (hμ : μ ≤ Cardinal.aleph.{0} Ordinal.omega0.{0}) :
    κ ^ μ ≤ (2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0}) := by
  have hA : (Cardinal.aleph.{0} Ordinal.omega0.{0}) ≠ 0 :=
    (Cardinal.aleph_pos _).ne'
  calc κ ^ μ ≤ (Cardinal.aleph.{0} Ordinal.omega0.{0}) ^ μ :=
        Cardinal.power_le_power_right hκ
    _ ≤ (Cardinal.aleph.{0} Ordinal.omega0.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0}) :=
        Cardinal.power_le_power_left hA hμ
    _ ≤ ((2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0})) ^
          (Cardinal.aleph.{0} Ordinal.omega0.{0}) :=
        Cardinal.power_le_power_right (Cardinal.cantor _).le
    _ = (2 : Cardinal.{0}) ^ ((Cardinal.aleph.{0} Ordinal.omega0.{0}) *
          (Cardinal.aleph.{0} Ordinal.omega0.{0})) :=
        (Cardinal.power_mul).symm
    _ = (2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0}) := by
        rw [Cardinal.mul_eq_self (Cardinal.aleph0_le_aleph _)]

theorem main : Hypothesis → Result := by
  intro h hs κ μ hκ hμ
  exact lt_of_le_of_lt (pow_le_two_pow_aleph_omega κ μ hκ hμ) (h hs)

theorem two_le_aleph0' : (2 : Cardinal.{0}) ≤ Cardinal.aleph0.{0} := by
  first
    | exact (Cardinal.natCast_lt_aleph0 (n := 2)).le
    | exact (Cardinal.natCast_lt_aleph0 2).le
    | exact (Cardinal.ofNat_lt_aleph0 2).le
    | exact Cardinal.ofNat_le_aleph0 2
    | exact le_of_lt (by simp)
    | exact_mod_cast (Cardinal.natCast_lt_aleph0 (n := 2)).le

theorem reverse : Result → Hypothesis := by
  intro h hs
  have h2 : (2 : Cardinal.{0}) ≤ Cardinal.aleph.{0} Ordinal.omega0.{0} :=
    two_le_aleph0'.trans (Cardinal.aleph0_le_aleph Ordinal.omega0.{0})
  exact h hs 2 _ h2 le_rfl
