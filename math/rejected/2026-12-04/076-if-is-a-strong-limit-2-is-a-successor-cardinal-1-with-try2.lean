-- @@ Hyp
/-- Shelah's open ℵ_ω problem: if ℵ_ω is a strong limit cardinal, then
2^(ℵ_ω) < ℵ_{ω₁}. Here ω is `Ordinal.omega0`, and ω₁ is the initial ordinal of ℵ₁. -/
def Hypothesis : Prop :=
  Cardinal.IsStrongLimit (Cardinal.aleph.{0} Ordinal.omega0.{0}) →
    (2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0}) <
      Cardinal.aleph.{0} (Cardinal.aleph.{0} 1).ord

-- @@ Stmt
/-- If ℵ_ω is a strong limit, then 2^(ℵ_ω) is the successor cardinal of ℵ_β
for some ordinal β with ω ≤ β < ω₁. -/
def Result : Prop :=
  Cardinal.IsStrongLimit (Cardinal.aleph.{0} Ordinal.omega0.{0}) →
    ∃ β : Ordinal.{0}, Ordinal.omega0.{0} ≤ β ∧ β < (Cardinal.aleph.{0} 1).ord ∧
      (2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0}) =
        Order.succ (Cardinal.aleph.{0} β)

-- @@ Proof
lemma lt_aleph1_iff' {c : Cardinal.{0}} : c < Cardinal.aleph.{0} 1 ↔ c ≤ Cardinal.aleph0 :=
  Cardinal.lt_aleph_one_iff

lemma aleph_succ' (β : Ordinal.{0}) :
    Cardinal.aleph.{0} (Order.succ β) = Order.succ (Cardinal.aleph.{0} β) := by
  apply le_antisymm
  · obtain ⟨γ, hγ⟩ := Cardinal.mem_range_aleph_iff.mpr
      ((Cardinal.aleph0_le_aleph β).trans (Order.le_succ (Cardinal.aleph.{0} β)))
    rw [← hγ]
    have h1 : Cardinal.aleph.{0} β < Cardinal.aleph.{0} γ := by
      rw [hγ]; exact Order.lt_succ _
    rw [Cardinal.aleph_lt_aleph] at h1
    exact Cardinal.aleph_le_aleph.mpr (Order.succ_le_of_lt h1)
  · exact Order.succ_le_of_lt (Cardinal.aleph_lt_aleph.mpr (Order.lt_succ β))

lemma koenig_pow (A : Cardinal.{0}) (hA0 : Cardinal.aleph0 ≤ A) :
    A < ((2 : Cardinal.{0}) ^ A).ord.cof := by
  have hAk : A < (2 : Cardinal.{0}) ^ A := Cardinal.cantor A
  have hκ : Cardinal.aleph0 ≤ (2 : Cardinal.{0}) ^ A := hA0.trans hAk.le
  by_contra h
  have h' : ((2 : Cardinal.{0}) ^ A).ord.cof ≤ A := not_lt.mp h
  have h1 := Cardinal.lt_power_cof_ord hκ
  have hne : ((2 : Cardinal.{0}) ^ A) ≠ 0 := (Cardinal.aleph0_pos.trans_le hκ).ne'
  have h2 : ((2 : Cardinal.{0}) ^ A) ^ ((2 : Cardinal.{0}) ^ A).ord.cof ≤
      ((2 : Cardinal.{0}) ^ A) ^ A := Cardinal.power_le_power_left hne h'
  have h3 : ((2 : Cardinal.{0}) ^ A) ^ A = (2 : Cardinal.{0}) ^ A := by
    rw [← Cardinal.power_mul, Cardinal.mul_eq_self hA0]
  rw [h3] at h2
  exact lt_irrefl _ (h1.trans_le h2)

theorem main : Hypothesis → Result := by
  intro H hSL
  have hA0 : Cardinal.aleph0 ≤ Cardinal.aleph.{0} Ordinal.omega0 := Cardinal.aleph0_le_aleph _
  have hAk : Cardinal.aleph.{0} Ordinal.omega0 <
      (2 : Cardinal.{0}) ^ Cardinal.aleph.{0} Ordinal.omega0 := Cardinal.cantor _
  have hκ : Cardinal.aleph0 ≤ (2 : Cardinal.{0}) ^ Cardinal.aleph.{0} Ordinal.omega0 :=
    hA0.trans hAk.le
  have hcof := koenig_pow (Cardinal.aleph.{0} Ordinal.omega0) hA0
  obtain ⟨α, hα⟩ := Cardinal.mem_range_aleph_iff.mpr hκ
  have hlt := H hSL
  rw [← hα, Cardinal.aleph_lt_aleph] at hlt
  have hcard : α.card ≤ Cardinal.aleph0 := lt_aleph1_iff'.mp (Cardinal.lt_ord.mp hlt)
  rcases Ordinal.zero_or_succ_or_isSuccLimit α with h0 | ⟨β, hβ⟩ | hlim
  · subst h0
    rw [Cardinal.aleph_zero] at hα
    rw [← hα] at hAk
    exact absurd (lt_of_le_of_lt hA0 hAk) (lt_irrefl _)
  · subst hβ
    have hω : Ordinal.omega0 ≤ β := by
      have h := hAk
      rw [← hα, aleph_succ', Order.lt_succ_iff, Cardinal.aleph_le_aleph] at h
      exact h
    refine ⟨β, hω, (Order.lt_succ β).trans hlt, ?_⟩
    rw [← aleph_succ', hα]
  · have h := hcof
    rw [← hα, Cardinal.ord_aleph, Ordinal.cof_omega hlim] at h
    exact absurd ((h.trans_le ((Ordinal.cof_le_card α).trans hcard)).trans_le hA0)
      (lt_irrefl _)

theorem reverse : Result → Hypothesis := by
  intro R hSL
  obtain ⟨β, _, hβ1, heq⟩ := R hSL
  rw [heq, ← aleph_succ', Cardinal.aleph_lt_aleph]
  have hc : β.card ≤ Cardinal.aleph0 := lt_aleph1_iff'.mp (Cardinal.lt_ord.mp hβ1)
  have hs : (Order.succ β).card = β.card + 1 := by
    first
      | exact Ordinal.card_succ β
      | (rw [Order.succ_eq_add_one]; exact Ordinal.card_add_one β)
      | simp
  apply Cardinal.lt_ord.mpr
  rw [hs]
  exact lt_aleph1_iff'.mpr (Cardinal.add_le_aleph0.mpr ⟨hc, Cardinal.one_le_aleph0⟩)
