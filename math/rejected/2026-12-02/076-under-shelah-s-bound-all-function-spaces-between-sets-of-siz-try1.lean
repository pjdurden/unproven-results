-- @@ Hyp
/-- Shelah's open ℵ_ω problem: if ℵ_ω is a strong limit cardinal, then
2^(ℵ_ω) < ℵ_{ω₁}. Here ω is `Ordinal.omega0`, and ω₁ is the initial ordinal of ℵ₁. -/
def Hypothesis : Prop :=
  Cardinal.IsStrongLimit (Cardinal.aleph.{0} Ordinal.omega0.{0}) →
    (2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0}) <
      Cardinal.aleph.{0} (Cardinal.aleph.{0} 1).ord

-- @@ Stmt
/-- If ℵ_ω is a strong limit, every function space `B → A` with `#A, #B ≤ ℵ_ω`
has cardinality below ℵ_{ω₁}. -/
def Result : Prop :=
  Cardinal.IsStrongLimit (Cardinal.aleph.{0} Ordinal.omega0.{0}) →
    ∀ (A B : Type),
      Cardinal.mk A ≤ Cardinal.aleph.{0} Ordinal.omega0.{0} →
      Cardinal.mk B ≤ Cardinal.aleph.{0} Ordinal.omega0.{0} →
      Cardinal.mk (B → A) < Cardinal.aleph.{0} (Cardinal.aleph.{0} 1).ord

-- @@ Proof
lemma alephOmega_ne_zero : Cardinal.aleph.{0} Ordinal.omega0.{0} ≠ 0 :=
  ne_of_gt (lt_of_lt_of_le Cardinal.aleph0_pos (Cardinal.aleph0_le_aleph _))

lemma two_le_aleph0' : (2 : Cardinal.{0}) ≤ Cardinal.aleph0 := by
  first
  | (rw [← Cardinal.mk_bool]; exact Cardinal.mk_le_aleph0)
  | (rw [← Cardinal.mk_bool]; exact (Cardinal.lt_aleph0_of_finite Bool).le)
  | exact (Cardinal.nat_lt_aleph0 2).le
  | exact_mod_cast (Cardinal.natCast_lt_aleph0 (n := 2)).le
  | exact Cardinal.ofNat_le_aleph0 2

lemma two_le_alephOmega : (2 : Cardinal.{0}) ≤ Cardinal.aleph.{0} Ordinal.omega0.{0} :=
  le_trans two_le_aleph0' (Cardinal.aleph0_le_aleph _)

lemma pow_le_two_pow_alephOmega (κ μ : Cardinal.{0})
    (hκ : κ ≤ Cardinal.aleph.{0} Ordinal.omega0.{0})
    (hμ : μ ≤ Cardinal.aleph.{0} Ordinal.omega0.{0}) :
    κ ^ μ ≤ (2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0}) := by
  calc κ ^ μ ≤ (Cardinal.aleph.{0} Ordinal.omega0.{0}) ^ μ :=
        Cardinal.power_le_power_right hκ
    _ ≤ (Cardinal.aleph.{0} Ordinal.omega0.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0}) :=
        Cardinal.power_le_power_left alephOmega_ne_zero hμ
    _ = (2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0}) :=
        Cardinal.power_self_eq (Cardinal.aleph0_le_aleph _)

theorem main : Hypothesis → Result := by
  intro hyp hsl A B hA hB
  rw [← Cardinal.power_def]
  exact lt_of_le_of_lt (pow_le_two_pow_alephOmega _ _ hA hB) (hyp hsl)

theorem reverse : Result → Hypothesis := by
  intro hR hsl
  have h := hR hsl Bool (Cardinal.aleph.{0} Ordinal.omega0.{0}).out
    (by rw [Cardinal.mk_bool]; exact two_le_alephOmega)
    (Cardinal.mk_out _).le
  rw [← Cardinal.power_def, Cardinal.mk_bool, Cardinal.mk_out] at h
  exact h
