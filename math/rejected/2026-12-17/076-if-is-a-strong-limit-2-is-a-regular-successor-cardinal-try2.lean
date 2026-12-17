-- @@ Hyp
/-- Shelah's open ℵ_ω problem: if ℵ_ω is a strong limit cardinal, then
2^(ℵ_ω) < ℵ_{ω₁}. Here ω is `Ordinal.omega0`, and ω₁ is the initial ordinal of ℵ₁. -/
def Hypothesis : Prop :=
  Cardinal.IsStrongLimit (Cardinal.aleph.{0} Ordinal.omega0.{0}) →
    (2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0}) <
      Cardinal.aleph.{0} (Cardinal.aleph.{0} 1).ord

-- @@ Stmt
/-- If ℵ_ω is a strong limit cardinal, then 2^(ℵ_ω) is a regular cardinal and is the
successor of some cardinal (so it is neither singular nor a limit cardinal). -/
def Result : Prop :=
  Cardinal.IsStrongLimit (Cardinal.aleph.{0} Ordinal.omega0.{0}) →
    Cardinal.IsRegular ((2 : Cardinal.{0}) ^ Cardinal.aleph.{0} Ordinal.omega0.{0}) ∧
      ∃ c : Cardinal.{0},
        (2 : Cardinal.{0}) ^ Cardinal.aleph.{0} Ordinal.omega0.{0} = Order.succ c

-- @@ Proof
open Cardinal

lemma cof_two_pow_gt (κ : Cardinal.{0}) (hκ : ℵ₀ ≤ κ) :
    κ < ((2 : Cardinal.{0}) ^ κ).ord.cof := by
  by_contra h
  push_neg at h
  have hd : ℵ₀ ≤ (2 : Cardinal.{0}) ^ κ := hκ.trans (Cardinal.cantor κ).le
  have hk := Cardinal.lt_power_cof_ord hd
  have h2 : ((2 : Cardinal.{0}) ^ κ) ^ ((2 : Cardinal.{0}) ^ κ).ord.cof
      ≤ ((2 : Cardinal.{0}) ^ κ) ^ κ :=
    Cardinal.power_le_power_left (Cardinal.aleph0_pos.trans_le hd).ne' h
  have h3 : ((2 : Cardinal.{0}) ^ κ) ^ κ = (2 : Cardinal.{0}) ^ κ := by
    rw [← Cardinal.power_mul, Cardinal.mul_eq_self hκ]
  exact absurd (hk.trans_le (h2.trans_eq h3)) (lt_irrefl _)

lemma exists_aleph_index (d : Cardinal.{0}) (hd : ℵ₀ < d) (Ω : Ordinal.{0})
    (hΩ : d < Cardinal.aleph Ω) : ∃ β, β < Ω ∧ d = Cardinal.aleph β := by
  obtain ⟨S, hS⟩ : ∃ S : Set Ordinal.{0}, S = {o | d < Cardinal.aleph o} := ⟨_, rfl⟩
  have mem : ∀ o, o ∈ S ↔ d < Cardinal.aleph o := by
    intro o; rw [hS]; rfl
  have hne : S.Nonempty := ⟨Ω, (mem Ω).2 hΩ⟩
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = sInf S := ⟨_, rfl⟩
  have hγS : d < Cardinal.aleph γ := by
    rw [hγ]; exact (mem _).1 (csInf_mem hne)
  have hmin : ∀ o, o < γ → Cardinal.aleph o ≤ d := by
    intro o ho
    by_contra h
    push_neg at h
    have := csInf_le' ((mem o).2 h)
    rw [← hγ] at this
    exact absurd ho (not_lt.mpr this)
  have hγΩ : γ ≤ Ω := by
    rw [hγ]; exact csInf_le' ((mem Ω).2 hΩ)
  rcases Ordinal.zero_or_succ_or_isSuccLimit γ with h0 | ⟨δ, hδ⟩ | hlim
  · exfalso
    rw [h0, Cardinal.aleph_zero] at hγS
    exact lt_asymm hd hγS
  · have hδγ : δ < γ := by rw [← hδ]; exact Order.lt_succ δ
    refine ⟨δ, lt_of_lt_of_le hδγ hγΩ, le_antisymm ?_ (hmin δ hδγ)⟩
    have hs : Cardinal.aleph (Order.succ δ) = Order.succ (Cardinal.aleph δ) := by
      first
        | exact Cardinal.aleph_succ δ
        | (rw [← Ordinal.add_one_eq_succ]; exact Cardinal.aleph_add_one δ)
        | simp
    rw [← hδ, hs] at hγS
    exact Order.lt_succ_iff.mp hγS
  · exfalso
    rw [Cardinal.aleph_limit hlim] at hγS
    have hle : (⨆ a : Set.Iio γ, Cardinal.aleph (a : Ordinal.{0})) ≤ d :=
      ciSup_le' fun a => hmin a a.2
    exact absurd (hγS.trans_le hle) (lt_irrefl _)

lemma key (κ : Cardinal.{0}) (hκ : ℵ₀ ≤ κ) (h1 : Cardinal.aleph (1 : Ordinal.{0}) ≤ κ)
    (hlt : (2 : Cardinal.{0}) ^ κ < Cardinal.aleph (Cardinal.aleph (1 : Ordinal.{0})).ord) :
    Cardinal.IsRegular ((2 : Cardinal.{0}) ^ κ) ∧
      ∃ c : Cardinal.{0}, (2 : Cardinal.{0}) ^ κ = Order.succ c := by
  have hd : ℵ₀ < (2 : Cardinal.{0}) ^ κ := hκ.trans_lt (Cardinal.cantor κ)
  have hcof := cof_two_pow_gt κ hκ
  obtain ⟨β, hβΩ, hβ⟩ := exists_aleph_index _ hd _ hlt
  rcases Ordinal.zero_or_succ_or_isSuccLimit β with h0 | ⟨δ, hδ⟩ | hlim
  · exfalso
    rw [hβ, h0, Cardinal.aleph_zero] at hd
    exact absurd hd (lt_irrefl _)
  · have hs : Cardinal.aleph (Order.succ δ) = Order.succ (Cardinal.aleph δ) := by
      first
        | exact Cardinal.aleph_succ δ
        | (rw [← Ordinal.add_one_eq_succ]; exact Cardinal.aleph_add_one δ)
        | simp
    have hdβ : (2 : Cardinal.{0}) ^ κ = Order.succ (Cardinal.aleph δ) := by
      rw [hβ, ← hδ, hs]
    refine ⟨?_, ⟨Cardinal.aleph δ, hdβ⟩⟩
    rw [hdβ]
    exact Cardinal.isRegular_succ (Cardinal.aleph0_le_aleph δ)
  · exfalso
    rw [hβ] at hcof
    have hc : (Cardinal.aleph β).ord.cof = β.cof := by
      first
        | exact Ordinal.cof_omega hlim
        | (rw [Cardinal.ord_aleph]; exact Ordinal.cof_omega hlim)
    have hcard : β.card < Cardinal.aleph 1 := Cardinal.lt_ord.mp hβΩ
    have hlt2 : β.cof < κ := (Ordinal.cof_le_card β).trans_lt (hcard.trans_le h1)
    rw [hc] at hcof
    exact absurd (hcof.trans hlt2) (lt_irrefl _)

theorem main : Hypothesis → Result := by
  intro hH
  unfold Hypothesis at hH
  unfold Result
  intro hsl
  have h1o : (1 : Ordinal.{0}) ≤ Ordinal.omega0 := by
    first
      | exact Ordinal.one_lt_omega0.le
      | exact Ordinal.one_le_omega0
      | exact le_of_lt (by simpa using Ordinal.nat_lt_omega0 1)
  exact key _ (Cardinal.aleph0_le_aleph _) (Cardinal.aleph_le_aleph.mpr h1o) (hH hsl)
