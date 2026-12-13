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
    ∀ κ μ : Cardinal.{0},
      κ ≤ Cardinal.aleph.{0} Ordinal.omega0.{0} →
      μ ≤ Cardinal.aleph.{0} Ordinal.omega0.{0} →
        κ ^ μ < Cardinal.aleph.{0} (Cardinal.aleph.{0} 1).ord

-- @@ Proof
theorem aleph0_le_alephOmega :
    Cardinal.aleph0.{0} ≤ Cardinal.aleph.{0} Ordinal.omega0.{0} :=
  Cardinal.aleph0_le_aleph _

theorem pow_le_two_pow_alephOmega (κ μ : Cardinal.{0})
    (hκ : κ ≤ Cardinal.aleph.{0} Ordinal.omega0.{0})
    (hμ : μ ≤ Cardinal.aleph.{0} Ordinal.omega0.{0}) :
    κ ^ μ ≤ (2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0}) := by
  have hA := aleph0_le_alephOmega
  have hlt : Cardinal.aleph.{0} Ordinal.omega0.{0} <
      (2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0}) :=
    Cardinal.cantor _
  have h1 : κ ≤ (2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0}) :=
    hκ.trans hlt.le
  have hne : (2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0}) ≠ 0 := by
    first
    | exact (bot_le.trans_lt hlt).ne'
    | exact ((Cardinal.zero_le _).trans_lt hlt).ne'
    | exact (zero_le'.trans_lt hlt).ne'
    | exact Cardinal.power_ne_zero _ two_ne_zero
  have h2 : κ ^ μ ≤
      ((2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0})) ^ μ := by
    first
    | exact Cardinal.power_le_power_right h1
    | gcongr
  have h3 : ((2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0})) ^ μ ≤
      ((2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0})) ^
        (Cardinal.aleph.{0} Ordinal.omega0.{0}) := by
    first
    | exact Cardinal.power_le_power_left hne hμ
    | gcongr
  have h4 : ((2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0})) ^
        (Cardinal.aleph.{0} Ordinal.omega0.{0}) =
      (2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0}) := by
    rw [← Cardinal.power_mul, Cardinal.mul_eq_self hA]
  exact h2.trans (h3.trans h4.le)

theorem main : Hypothesis → Result := by
  intro H hs κ μ hκ hμ
  exact lt_of_le_of_lt (pow_le_two_pow_alephOmega κ μ hκ hμ) (H hs)

theorem reverse : Result → Hypothesis := by
  intro R hs
  have hA := aleph0_le_alephOmega
  have h := R hs _ _ le_rfl le_rfl
  have he : (Cardinal.aleph.{0} Ordinal.omega0.{0}) ^
      (Cardinal.aleph.{0} Ordinal.omega0.{0}) =
      (2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0}) :=
    Cardinal.power_self_eq hA
  rw [he] at h
  exact h
