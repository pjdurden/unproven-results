-- @@ Hyp
/-- Shelah's open ℵ_ω problem: if ℵ_ω is a strong limit cardinal, then
2^(ℵ_ω) < ℵ_{ω₁}. Here ω is `Ordinal.omega0`, and ω₁ is the initial ordinal of ℵ₁. -/
def Hypothesis : Prop :=
  Cardinal.IsStrongLimit (Cardinal.aleph.{0} Ordinal.omega0.{0}) →
    (2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0}) <
      Cardinal.aleph.{0} (Cardinal.aleph.{0} 1).ord

-- @@ Stmt
/-- If ℵ_ω is a strong limit cardinal, only countably many cardinals lie below 2^(ℵ_ω). -/
def Result : Prop :=
  Cardinal.IsStrongLimit (Cardinal.aleph.{0} Ordinal.omega0.{0}) →
    (Set.Iio ((2 : Cardinal.{0}) ^ Cardinal.aleph.{0} Ordinal.omega0.{0})).Countable

-- @@ Proof
theorem countable_Iio_of_card_le {β : Ordinal.{0}} (h : β.card ≤ Cardinal.aleph0) :
    (Set.Iio β).Countable := by
  rw [← Set.countable_coe_iff, ← Cardinal.mk_le_aleph0_iff]
  first
  | (rw [Ordinal.mk_Iio_ordinal]; exact Cardinal.lift_le_aleph0.mpr h)
  | (rw [Cardinal.mk_Iio_ordinal]; exact Cardinal.lift_le_aleph0.mpr h)
  | (rw [Ordinal.mk_initialSeg]; exact Cardinal.lift_le_aleph0.mpr h)
  | (simp only [Ordinal.mk_Iio_ordinal, Cardinal.lift_le_aleph0]; exact h)

theorem exists_aleph_eq {c : Cardinal.{0}} (hc : Cardinal.aleph0 ≤ c) :
    ∃ α : Ordinal.{0}, Cardinal.aleph α = c := by
  first
  | (obtain ⟨α, hα⟩ := Cardinal.exists_aleph.mp hc; exact ⟨α, hα.symm⟩)
  | exact (show c ∈ Set.range Cardinal.aleph by rw [Cardinal.range_aleph]; exact hc)
  | (refine ⟨Cardinal.preAleph.symm c - Ordinal.omega0, ?_⟩
     have h1 : Ordinal.omega0 ≤ Cardinal.preAleph.symm c := by
       rw [OrderIso.le_symm_apply, Cardinal.preAleph_omega0]; exact hc
     rw [Cardinal.aleph_eq_preAleph, Ordinal.add_sub_cancel_of_le h1,
       OrderIso.apply_symm_apply])

theorem aleph_lt_iff {a b : Ordinal.{0}} :
    Cardinal.aleph a < Cardinal.aleph b ↔ a < b := by
  first
  | exact Cardinal.aleph_lt_aleph
  | exact Cardinal.aleph_lt
  | exact Cardinal.aleph.lt_iff_lt
  | simp

theorem countable_Iio_of_lt_aleph_omega1 {c : Cardinal.{0}} (hc0 : Cardinal.aleph0 ≤ c)
    (hc : c < Cardinal.aleph (Cardinal.aleph.{0} 1).ord) : (Set.Iio c).Countable := by
  obtain ⟨α, rfl⟩ := exists_aleph_eq hc0
  have hα : α < (Cardinal.aleph.{0} 1).ord := aleph_lt_iff.mp hc
  have hαc : α.card ≤ Cardinal.aleph0 := by
    have h1 : α.card < Cardinal.aleph.{0} 1 := Cardinal.lt_ord.mp hα
    first
    | exact Cardinal.lt_aleph_one_iff.mp h1
    | (rw [← Cardinal.succ_aleph0] at h1; exact Order.lt_succ_iff.mp h1)
  have hsub : Set.Iio (Cardinal.aleph α) ⊆
      Set.range (fun n : ℕ => (n : Cardinal.{0})) ∪ Cardinal.aleph '' Set.Iio α := by
    intro d hd
    rcases lt_or_ge d Cardinal.aleph0 with h | h
    · left
      obtain ⟨n, rfl⟩ := Cardinal.lt_aleph0.mp h
      exact ⟨n, rfl⟩
    · right
      obtain ⟨β, rfl⟩ := exists_aleph_eq h
      exact ⟨β, aleph_lt_iff.mp (Set.mem_Iio.mp hd), rfl⟩
  exact ((Set.countable_range _).union ((countable_Iio_of_card_le hαc).image _)).mono hsub

theorem main : Hypothesis → Result := by
  intro hH hs
  have hlt := hH hs
  have h0 : Cardinal.aleph0 ≤ (2 : Cardinal.{0}) ^ Cardinal.aleph.{0} Ordinal.omega0.{0} :=
    (Cardinal.aleph0_le_aleph _).trans (Cardinal.cantor _).le
  exact countable_Iio_of_lt_aleph_omega1 h0 hlt
