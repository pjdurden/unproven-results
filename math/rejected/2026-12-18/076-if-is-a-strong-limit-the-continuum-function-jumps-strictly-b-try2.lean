-- @@ Hyp
/-- Shelah's open ℵ_ω problem: if ℵ_ω is a strong limit cardinal, then
2^(ℵ_ω) < ℵ_{ω₁}. Here ω is `Ordinal.omega0`, and ω₁ is the initial ordinal of ℵ₁. -/
def Hypothesis : Prop :=
  Cardinal.IsStrongLimit (Cardinal.aleph.{0} Ordinal.omega0.{0}) →
    (2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0}) <
      Cardinal.aleph.{0} (Cardinal.aleph.{0} 1).ord

-- @@ Stmt
/-- If `ℵ_ω` is a strong limit, then `2^(ℵ_ω) < 2^κ` for every cardinal `κ ≥ ℵ_{ω₁}`:
the continuum function cannot stay flat from `ℵ_ω` up to `ℵ_{ω₁}` or beyond. -/
def Result : Prop :=
  Cardinal.IsStrongLimit (Cardinal.aleph.{0} Ordinal.omega0.{0}) →
    ∀ κ : Cardinal.{0}, Cardinal.aleph.{0} (Cardinal.aleph.{0} 1).ord ≤ κ →
      (2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0}) < (2 : Cardinal.{0}) ^ κ

-- @@ Proof
theorem main : Hypothesis → Result := by
  intro h hs κ hk
  exact ((h hs).trans_le hk).trans (Cardinal.cantor κ)
