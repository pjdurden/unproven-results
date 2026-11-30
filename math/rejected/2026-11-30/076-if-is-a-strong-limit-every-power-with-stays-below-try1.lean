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
theorem main : Hypothesis → Result := by
  intro h hs κ μ hκ hμ
  have hA : Cardinal.aleph0 ≤ Cardinal.aleph.{0} Ordinal.omega0.{0} :=
    Cardinal.aleph0_le_aleph _
  have hne : Cardinal.aleph.{0} Ordinal.omega0.{0} ≠ 0 :=
    (lt_of_lt_of_le Cardinal.aleph0_pos hA).ne'
  calc κ ^ μ ≤ Cardinal.aleph.{0} Ordinal.omega0.{0} ^ μ :=
        Cardinal.power_le_power_right hκ
    _ ≤ Cardinal.aleph.{0} Ordinal.omega0.{0} ^ Cardinal.aleph.{0} Ordinal.omega0.{0} :=
        Cardinal.power_le_power_left hne hμ
    _ = 2 ^ Cardinal.aleph.{0} Ordinal.omega0.{0} := Cardinal.power_self_eq hA
    _ < Cardinal.aleph.{0} (Cardinal.aleph.{0} 1).ord := h hs

theorem reverse : Result → Hypothesis := by
  intro r hs
  have hA : Cardinal.aleph0 ≤ Cardinal.aleph.{0} Ordinal.omega0.{0} :=
    Cardinal.aleph0_le_aleph _
  have h2 : (2 : Cardinal.{0}) ≤ Cardinal.aleph0 := by
    first
      | exact (Cardinal.lt_aleph0.2 ⟨2, by simp⟩).le
      | exact (Cardinal.lt_aleph0.2 ⟨2, by norm_cast⟩).le
      | exact (Cardinal.lt_aleph0.2 ⟨2, rfl⟩).le
      | exact_mod_cast (Cardinal.natCast_lt_aleph0 2).le
      | exact (Cardinal.ofNat_lt_aleph0 (n := 2)).le
  exact r hs 2 _ (le_trans h2 hA) le_rfl
