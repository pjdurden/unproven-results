-- @@ Hyp
/-- Shelah's open ℵ_ω problem: if ℵ_ω is a strong limit cardinal, then
2^(ℵ_ω) < ℵ_{ω₁}. Here ω is `Ordinal.omega0`, and ω₁ is the initial ordinal of ℵ₁. -/
def Hypothesis : Prop :=
  Cardinal.IsStrongLimit (Cardinal.aleph.{0} Ordinal.omega0.{0}) →
    (2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0}) <
      Cardinal.aleph.{0} (Cardinal.aleph.{0} 1).ord

-- @@ Stmt
def Result : Prop :=
  Cardinal.IsStrongLimit (Cardinal.aleph.{0} Ordinal.omega0.{0}) →
    ∃ β : Ordinal.{0}, β < (Cardinal.aleph.{0} 1).ord ∧ Ordinal.omega0 ≤ β ∧
      (2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0}) = Cardinal.aleph.{0} (β + 1) ∧
      ((2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0})).ord.cof =
        (2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0})

-- @@ Proof
open Cardinal Ordinal

lemma aleph_lt_iff' {a b : Ordinal.{0}} :
    Cardinal.aleph a < Cardinal.aleph b ↔ a < b := by
  first
  | exact Cardinal.aleph_lt_aleph
  | exact Cardinal.aleph_lt
  | exact Cardinal.aleph.lt_iff_lt
  | exact Cardinal.aleph_strictMono.lt_iff_lt

lemma ord_aleph' (o : Ordinal.{0}) : (Cardinal.aleph o).ord = Ordinal.omega o := by
  first
  | exact Cardinal.ord_aleph o
  | exact Ordinal.ord_aleph o
  | simp

lemma cof_omega' {o : Ordinal.{0}} (ho : Order.IsSuccLimit o) :
    (Ordinal.omega o).cof = o.cof := by
  first
  | exact Ordinal.cof_omega ho
  | exact Cardinal.cof_omega ho

lemma cof_omega_add_one' (o : Ordinal.{0}) :
    (Ordinal.omega (o + 1)).cof = Cardinal.aleph (o + 1) := by
  first
  | exact Ordinal.cof_omega_add_one o
  | exact Cardinal.cof_omega_add_one o

lemma succ_eq' (β : Ordinal.{0}) : Order.succ β = β + 1 := by
  first
  | exact (Ordinal.add_one_eq_succ β).symm
  | exact Order.succ_eq_add_one β

lemma not_lt_zero'' (o : Ordinal.{0}) : ¬ o < 0 := by
  first
  | exact not_lt.mpr (Ordinal.zero_le o)
  | exact not_lt.mpr (zero_le o)
  | exact not_lt.mpr bot_le
  | simp

lemma cof_gt (κ : Cardinal.{0}) (hκ : Cardinal.aleph0 ≤ κ) :
    κ < ((2 : Cardinal.{0}) ^ κ).ord.cof := by
  have h0 : Cardinal.aleph0 ≤ (2 : Cardinal.{0}) ^ κ := hκ.trans (Cardinal.cantor κ).le
  by_contra hle
  push_neg at hle
  have h1 := Cardinal.lt_power_cof_ord h0
  have hne : (2 : Cardinal.{0}) ^ κ ≠ 0 := (lt_of_lt_of_le Cardinal.aleph0_pos h0).ne'
  have h2 : ((2 : Cardinal.{0}) ^ κ) ^ ((2 : Cardinal.{0}) ^ κ).ord.cof ≤
      ((2 : Cardinal.{0}) ^ κ) ^ κ :=
    Cardinal.power_le_power_left hne hle
  have h3 : ((2 : Cardinal.{0}) ^ κ) ^ κ = (2 : Cardinal.{0}) ^ κ := by
    rw [← Cardinal.power_mul, Cardinal.mul_eq_self hκ]
  exact lt_irrefl _ (lt_of_lt_of_le h1 (h2.trans h3.le))

theorem main : Hypothesis → Result := by
  intro hyp hsl
  have hlt := hyp hsl
  set κ := Cardinal.aleph.{0} Ordinal.omega0.{0} with hκdef
  have hκ : Cardinal.aleph0 ≤ κ := Cardinal.aleph0_le_aleph _
  have hcof := cof_gt κ hκ
  have h0 : Cardinal.aleph0 ≤ (2 : Cardinal.{0}) ^ κ := hκ.trans (Cardinal.cantor κ).le
  have hκc : κ < (2 : Cardinal.{0}) ^ κ := Cardinal.cantor κ
  obtain ⟨α, hα⟩ := Cardinal.mem_range_aleph_iff.mpr h0
  have hα1 : α < Ordinal.omega 1 := by
    have h' : Cardinal.aleph α < Cardinal.aleph (Cardinal.aleph.{0} 1).ord := by
      rw [hα]; exact hlt
    have h'' := aleph_lt_iff'.mp h'
    rwa [ord_aleph'] at h''
  have hord : ((2 : Cardinal.{0}) ^ κ).ord = Ordinal.omega α := by
    rw [← hα, ord_aleph']
  rcases Ordinal.zero_or_succ_or_isSuccLimit α with h | ⟨β, rfl⟩ | h
  · exfalso
    subst h
    have h' : Cardinal.aleph.{0} Ordinal.omega0 < Cardinal.aleph 0 := by
      rw [hα]; exact hκc
    exact not_lt_zero'' _ (aleph_lt_iff'.mp h')
  · have hβ : Order.succ β = β + 1 := succ_eq' β
    refine ⟨β, ?_, ?_, ?_, ?_⟩
    · rw [ord_aleph']
      exact lt_trans (Order.lt_succ β) hα1
    · have h1 : Ordinal.omega0 < Order.succ β := by
        apply aleph_lt_iff'.mp
        rw [hα]; exact hκc
      exact Order.lt_succ_iff.mp h1
    · rw [← hα, hβ]
    · rw [hord, hβ, cof_omega_add_one', ← hβ, hα]
  · exfalso
    have hc : ((2 : Cardinal.{0}) ^ κ).ord.cof = Cardinal.aleph0 := by
      rw [hord, cof_omega' h]
      exact Ordinal.cof_eq_aleph0_of_isSuccLimit h hα1
    rw [hc] at hcof
    exact absurd hκ (not_le.mpr hcof)

theorem reverse : Result → Hypothesis := by
  intro hr hsl
  obtain ⟨β, hβ1, -, heq, -⟩ := hr hsl
  rw [heq, aleph_lt_iff', Cardinal.lt_ord]
  rw [Cardinal.lt_ord] at hβ1
  rw [Ordinal.card_add, Ordinal.card_one]
  exact Cardinal.add_lt_of_lt (Cardinal.aleph0_le_aleph 1) hβ1
    (Cardinal.one_lt_aleph0.trans_le (Cardinal.aleph0_le_aleph 1))
