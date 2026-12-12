-- @@ Hyp
/-- Shelah's open ℵ_ω problem: if ℵ_ω is a strong limit cardinal, then
2^(ℵ_ω) < ℵ_{ω₁}. Here ω is `Ordinal.omega0`, and ω₁ is the initial ordinal of ℵ₁. -/
def Hypothesis : Prop :=
  Cardinal.IsStrongLimit (Cardinal.aleph.{0} Ordinal.omega0.{0}) →
    (2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0}) <
      Cardinal.aleph.{0} (Cardinal.aleph.{0} 1).ord

-- @@ Stmt
/-- If ℵ_ω is a strong limit cardinal, then any cardinal κ whose power set has the
same size as that of ℵ_ω satisfies ℵ_ω ≤ κ < ℵ_{ω₁}. In particular the continuum
function never returns to the value 2^(ℵ_ω) at or above ℵ_{ω₁}. -/
def Result : Prop :=
  Cardinal.IsStrongLimit (Cardinal.aleph.{0} Ordinal.omega0.{0}) →
    ∀ κ : Cardinal.{0},
      (2 : Cardinal.{0}) ^ κ = (2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0}) →
        Cardinal.aleph.{0} Ordinal.omega0.{0} ≤ κ ∧
          κ < Cardinal.aleph.{0} (Cardinal.aleph.{0} 1).ord

-- @@ Proof
theorem main : Hypothesis → Result := by
  intro hH hs κ hk
  have h1 := hH hs
  constructor
  · by_contra h
    have h' : κ < Cardinal.aleph.{0} Ordinal.omega0.{0} := not_le.mp h
    have h2 : (2 : Cardinal.{0}) ^ κ < Cardinal.aleph.{0} Ordinal.omega0.{0} := by
      first
        | exact hs.two_power_lt h'
        | exact hs.two_pow_lt h'
        | exact hs.2 h'
        | exact hs.2 _ h'
    rw [hk] at h2
    exact lt_irrefl _ (lt_trans h2 (Cardinal.cantor _))
  · by_contra h
    have h' : Cardinal.aleph.{0} (Cardinal.aleph.{0} 1).ord ≤ κ := not_lt.mp h
    have h3 : κ < (2 : Cardinal.{0}) ^ κ := Cardinal.cantor κ
    rw [hk] at h3
    exact lt_irrefl _ (lt_trans (lt_of_le_of_lt h' h3) h1)
