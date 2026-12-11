-- @@ Hyp
/-- Shelah's open ℵ_ω problem: if ℵ_ω is a strong limit cardinal, then
2^(ℵ_ω) < ℵ_{ω₁}. Here ω is `Ordinal.omega0`, and ω₁ is the initial ordinal of ℵ₁. -/
def Hypothesis : Prop :=
  Cardinal.IsStrongLimit (Cardinal.aleph.{0} Ordinal.omega0.{0}) →
    (2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0}) <
      Cardinal.aleph.{0} (Cardinal.aleph.{0} 1).ord

-- @@ Stmt
/-- If ℵ_ω is a strong limit, then 2^(ℵ_ω) is a successor cardinal κ⁺ with κ ≥ ℵ_ω. -/
def Result : Prop :=
  Cardinal.IsStrongLimit (Cardinal.aleph.{0} Ordinal.omega0.{0}) →
    ∃ κ : Cardinal.{0}, Cardinal.aleph.{0} Ordinal.omega0.{0} ≤ κ ∧
      (2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0}) = Order.succ κ

-- @@ Proof
theorem konig_two_pow (κ : Cardinal.{0}) (hκ : Cardinal.aleph0 ≤ κ) :
    κ < ((2 : Cardinal.{0}) ^ κ).ord.cof := by
  by_contra h
  push_neg at h
  have h2 : Cardinal.aleph0 ≤ (2 : Cardinal.{0}) ^ κ :=
    hκ.trans (Cardinal.cantor κ).le
  have hlt := Cardinal.lt_power_cof_ord h2
  have hne : (2 : Cardinal.{0}) ^ κ ≠ 0 :=
    (lt_of_lt_of_le Cardinal.aleph0_pos h2).ne'
  have hle : ((2 : Cardinal.{0}) ^ κ) ^ ((2 : Cardinal.{0}) ^ κ).ord.cof
      ≤ ((2 : Cardinal.{0}) ^ κ) ^ κ :=
    Cardinal.power_le_power_left hne h
  have heq : ((2 : Cardinal.{0}) ^ κ) ^ κ = (2 : Cardinal.{0}) ^ κ := by
    rw [← Cardinal.power_mul, Cardinal.mul_eq_self hκ]
  exact absurd (lt_of_lt_of_le hlt (hle.trans heq.le)) (lt_irrefl _)

theorem succ_of_bounds (c : Cardinal.{0})
    (hcant : Cardinal.aleph.{0} Ordinal.omega0.{0} < c)
    (hK : Cardinal.aleph.{0} Ordinal.omega0.{0} < c.ord.cof)
    (hlt : c < Cardinal.aleph.{0} (Cardinal.aleph.{0} 1).ord) :
    ∃ κ : Cardinal.{0}, Cardinal.aleph.{0} Ordinal.omega0.{0} ≤ κ ∧ c = Order.succ κ := by
  obtain ⟨o, ho⟩ : ∃ o, Cardinal.preAleph.symm c = o := ⟨_, rfl⟩
  have hco : Cardinal.preAleph o = c := by
    rw [← ho]; exact Cardinal.preAleph.apply_symm_apply c
  have ho_lt : o < Ordinal.omega0 + (Cardinal.aleph.{0} 1).ord := by
    have h := Cardinal.preAleph.symm.lt_iff_lt.2 hlt
    rwa [Cardinal.preAleph_symm_aleph, ho] at h
  rcases Ordinal.zero_or_succ_or_isSuccLimit o with h0 | ⟨γ, hγ⟩ | hlim
  · exfalso
    have hA : Cardinal.aleph0 ≤ Cardinal.aleph.{0} Ordinal.omega0.{0} := by
      first | exact Cardinal.aleph0_le_aleph _ | exact Cardinal.aleph0_le_aleph
    have h1 : Cardinal.aleph0 < c := lt_of_le_of_lt hA hcant
    have h2 := Cardinal.preAleph.symm.lt_iff_lt.2 h1
    rw [Cardinal.preAleph_symm_aleph0, ho, h0] at h2
    first
      | exact (Ordinal.not_lt_zero _) h2
      | exact absurd h2 (not_lt_of_le (Ordinal.zero_le _))
      | simp at h2
  · have hs : c = Order.succ (Cardinal.preAleph γ) := by
      rw [← hco, ← hγ]
      first
        | exact Cardinal.preAleph_succ γ
        | exact OrderIso.map_succ _ γ
        | simp
    refine ⟨Cardinal.preAleph γ, ?_, hs⟩
    rw [hs] at hcant
    exact Order.lt_succ_iff.1 hcant
  · exfalso
    have hord : c.ord = Ordinal.preOmega o := by
      rw [← hco]
      first
        | exact Cardinal.ord_preAleph o
        | rfl
        | simp
    have hcof : c.ord.cof = o.cof := by
      rw [hord]; exact Ordinal.cof_preOmega hlim.isSuccPrelimit
    have h4 : Cardinal.aleph.{0} 1 < Cardinal.aleph.{0} Ordinal.omega0.{0} := by
      first
        | exact Cardinal.aleph_lt_aleph.2 Ordinal.one_lt_omega0
        | exact Cardinal.aleph_lt_aleph.2 (by exact_mod_cast Ordinal.nat_lt_omega0 1)
    have h3 : Cardinal.aleph0 < Cardinal.aleph.{0} Ordinal.omega0.{0} := by
      first
        | exact Cardinal.aleph0_lt_aleph_one.trans h4
        | (rw [← Cardinal.aleph_zero]; exact Cardinal.aleph_lt_aleph.2 Ordinal.omega0_pos)
    have hcard : o.card < Cardinal.aleph.{0} Ordinal.omega0.{0} := by
      have h1 : o.card ≤ (Ordinal.omega0 + (Cardinal.aleph.{0} 1).ord).card := by
        first
          | exact Ordinal.card_le_card ho_lt.le
          | exact Ordinal.card_mono ho_lt.le
          | gcongr
      have h2 : (Ordinal.omega0 + (Cardinal.aleph.{0} 1).ord).card
          = Cardinal.aleph0 + Cardinal.aleph.{0} 1 := by
        first
          | rw [Ordinal.card_add, Ordinal.card_omega0, Cardinal.card_ord]
          | simp
      calc o.card ≤ _ := h1
        _ = _ := h2
        _ < _ := Cardinal.add_lt_of_lt h3.le h3 h4
    have hbig := (hK.trans_eq hcof).trans_le (Ordinal.cof_le_card o)
    exact lt_asymm hbig hcard

theorem main : Hypothesis → Result := by
  intro hH hs
  have hA : Cardinal.aleph0 ≤ Cardinal.aleph.{0} Ordinal.omega0.{0} := by
    first | exact Cardinal.aleph0_le_aleph _ | exact Cardinal.aleph0_le_aleph
  exact succ_of_bounds _ (Cardinal.cantor _) (konig_two_pow _ hA) (hH hs)
