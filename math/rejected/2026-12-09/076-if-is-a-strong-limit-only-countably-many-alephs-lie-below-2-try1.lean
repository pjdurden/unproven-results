-- @@ Hyp
/-- Shelah's open ℵ_ω problem: if ℵ_ω is a strong limit cardinal, then
2^(ℵ_ω) < ℵ_{ω₁}. Here ω is `Ordinal.omega0`, and ω₁ is the initial ordinal of ℵ₁. -/
def Hypothesis : Prop :=
  Cardinal.IsStrongLimit (Cardinal.aleph.{0} Ordinal.omega0.{0}) →
    (2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0}) <
      Cardinal.aleph.{0} (Cardinal.aleph.{0} 1).ord

-- @@ Stmt
/-- If ℵ_ω is a strong limit, then only countably many ordinals α satisfy ℵ_α ≤ 2^(ℵ_ω),
i.e. there are only countably many infinite cardinals up to 2^(ℵ_ω). -/
def Result : Prop :=
  Cardinal.IsStrongLimit (Cardinal.aleph.{0} Ordinal.omega0.{0}) →
    {α : Ordinal.{0} |
      Cardinal.aleph.{0} α ≤ (2 : Cardinal.{0}) ^ Cardinal.aleph.{0} Ordinal.omega0.{0}}.Countable

-- @@ Proof
open Cardinal

theorem card_Iio_wild (o : Ordinal.{0}) :
    Cardinal.mk (Set.Iio o) = Cardinal.lift.{1} o.card := by
  first
  | exact Ordinal.cardinalMk_Iio o
  | exact Cardinal.mk_Iio_ordinal o

theorem aleph_one_eq_succ_wild : Cardinal.aleph.{0} 1 = Order.succ Cardinal.aleph0.{0} := by
  first
  | exact Cardinal.succ_aleph0.symm
  | rw [← Ordinal.succ_zero, Cardinal.aleph_succ, Cardinal.aleph_zero]

theorem aleph_le_aleph_wild {a b : Ordinal.{0}} :
    Cardinal.aleph.{0} a ≤ Cardinal.aleph.{0} b ↔ a ≤ b := by
  first
  | exact Cardinal.aleph_le_aleph
  | exact Cardinal.aleph.le_iff_le

theorem aleph_lt_aleph_wild {a b : Ordinal.{0}} :
    Cardinal.aleph.{0} a < Cardinal.aleph.{0} b ↔ a < b := by
  first
  | exact Cardinal.aleph_lt_aleph
  | exact Cardinal.aleph.lt_iff_lt

theorem exists_aleph_wild {c : Cardinal.{0}} (h : Cardinal.aleph0.{0} ≤ c) :
    ∃ β : Ordinal.{0}, Cardinal.aleph.{0} β = c := by
  first
  | exact Cardinal.mem_range_aleph_iff.2 h
  | exact (show c ∈ Set.range Cardinal.aleph.{0} by rw [Cardinal.range_aleph]; exact h)
  | exact (Cardinal.exists_aleph.1 h).imp fun _ e => e.symm
  | (refine ⟨Cardinal.preAleph.symm c - Ordinal.omega0, ?_⟩
     have hω : Ordinal.omega0 ≤ Cardinal.preAleph.symm c := by
       rw [OrderIso.le_symm_apply, Cardinal.preAleph_omega0]; exact h
     rw [Cardinal.aleph_eq_preAleph, Ordinal.add_sub_cancel_of_le hω,
       OrderIso.apply_symm_apply])
  | (refine ⟨Cardinal.aleph'.symm c - Ordinal.omega0, ?_⟩
     have hω : Ordinal.omega0 ≤ Cardinal.aleph'.symm c := by
       rw [OrderIso.le_symm_apply, Cardinal.aleph'_omega0]; exact h
     rw [Cardinal.aleph_eq_aleph', Ordinal.add_sub_cancel_of_le hω,
       OrderIso.apply_symm_apply])

theorem iio_countable_of_lt_omega1 {γ : Ordinal.{0}} (h : γ < (Cardinal.aleph.{0} 1).ord) :
    (Set.Iio γ).Countable := by
  have h1 : γ.card < Cardinal.aleph.{0} 1 := Cardinal.lt_ord.1 h
  have h2 : γ.card ≤ Cardinal.aleph0.{0} :=
    Order.lt_succ_iff.1 (lt_of_lt_of_eq h1 aleph_one_eq_succ_wild)
  have h3 : Cardinal.mk (Set.Iio γ) ≤ Cardinal.aleph0.{1} := by
    rw [card_Iio_wild]
    first
    | exact Cardinal.lift_le_aleph0.2 h2
    | simpa using h2
  exact Set.countable_coe_iff.1 (Cardinal.mk_le_aleph0_iff.1 h3)

theorem main : Hypothesis → Result := by
  intro H
  unfold Result
  intro hs
  have hlt := H hs
  have hinf : Cardinal.aleph0.{0} ≤
      (2 : Cardinal.{0}) ^ Cardinal.aleph.{0} Ordinal.omega0.{0} :=
    (Cardinal.aleph0_le_aleph _).trans (Cardinal.cantor _).le
  obtain ⟨β, hβ⟩ := exists_aleph_wild hinf
  have hlt' : Cardinal.aleph.{0} β < Cardinal.aleph.{0} (Cardinal.aleph.{0} 1).ord :=
    lt_of_eq_of_lt hβ hlt
  have hβ1 : β < (Cardinal.aleph.{0} 1).ord := aleph_lt_aleph_wild.1 hlt'
  refine ((iio_countable_of_lt_omega1 hβ1).union (Set.countable_singleton β)).mono ?_
  intro α hα
  have hα' : Cardinal.aleph.{0} α ≤
      (2 : Cardinal.{0}) ^ Cardinal.aleph.{0} Ordinal.omega0.{0} := hα
  have hle : α ≤ β := aleph_le_aleph_wild.1 (le_of_le_of_eq hα' hβ.symm)
  rcases lt_or_eq_of_le hle with h | h
  · exact Or.inl h
  · exact Or.inr h

theorem reverse : Result → Hypothesis := by
  intro R
  unfold Hypothesis
  intro hs
  have hc := R hs
  by_contra hne
  have hge := not_lt.1 hne
  have hsub : Set.Iio (Cardinal.aleph.{0} 1).ord ⊆
      {α : Ordinal.{0} |
        Cardinal.aleph.{0} α ≤ (2 : Cardinal.{0}) ^ Cardinal.aleph.{0} Ordinal.omega0.{0}} := by
    intro α hα
    have hα' : α < (Cardinal.aleph.{0} 1).ord := hα
    have h1 : Cardinal.aleph.{0} α ≤ Cardinal.aleph.{0} (Cardinal.aleph.{0} 1).ord :=
      aleph_le_aleph_wild.2 (le_of_lt hα')
    exact h1.trans hge
  have hcount := hc.mono hsub
  have h1 : Cardinal.mk (Set.Iio (Cardinal.aleph.{0} 1).ord) ≤ Cardinal.aleph0.{1} :=
    Cardinal.mk_le_aleph0_iff.2 hcount.to_subtype
  have e := card_Iio_wild (Cardinal.aleph.{0} 1).ord
  rw [Cardinal.card_ord] at e
  have h2 : Cardinal.lift.{1} (Cardinal.aleph.{0} 1) ≤ Cardinal.aleph0.{1} :=
    e.symm.trans_le h1
  have h3 : Cardinal.aleph.{0} 1 ≤ Cardinal.aleph0.{0} := by
    first
    | exact Cardinal.lift_le_aleph0.1 h2
    | simpa using h2
  have h4 : Cardinal.aleph0.{0} < Cardinal.aleph.{0} 1 := by
    first
    | exact Cardinal.aleph0_lt_aleph_one
    | (rw [aleph_one_eq_succ_wild]; exact Order.lt_succ _)
  exact absurd h3 (not_le.2 h4)
