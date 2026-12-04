-- @@ Hyp
/-- Shelah's open ℵ_ω problem: if ℵ_ω is a strong limit cardinal, then
2^(ℵ_ω) < ℵ_{ω₁}. Here ω is `Ordinal.omega0`, and ω₁ is the initial ordinal of ℵ₁. -/
def Hypothesis : Prop :=
  Cardinal.IsStrongLimit (Cardinal.aleph.{0} Ordinal.omega0.{0}) →
    (2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0}) <
      Cardinal.aleph.{0} (Cardinal.aleph.{0} 1).ord

-- @@ Stmt
/-- If ℵ_ω is a strong limit cardinal, the continuum function strictly grows
somewhere in the interval (ℵ_ω, ℵ_{ω₁}): some κ in that interval has 2^(ℵ_ω) < 2^κ. -/
def Result : Prop :=
  Cardinal.IsStrongLimit (Cardinal.aleph.{0} Ordinal.omega0.{0}) →
    ∃ κ : Cardinal.{0},
      Cardinal.aleph.{0} Ordinal.omega0.{0} < κ ∧
      κ < Cardinal.aleph.{0} (Cardinal.aleph.{0} 1).ord ∧
      (2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0}) < (2 : Cardinal.{0}) ^ κ

-- @@ Proof
theorem main : Hypothesis → Result := by
  intro h hs
  exact ⟨(2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0}),
    Cardinal.cantor _, h hs, Cardinal.cantor _⟩
