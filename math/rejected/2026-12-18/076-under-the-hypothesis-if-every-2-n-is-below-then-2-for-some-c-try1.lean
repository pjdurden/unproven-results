-- @@ Hyp
/-- Shelah's open ℵ_ω problem: if ℵ_ω is a strong limit cardinal, then
2^(ℵ_ω) < ℵ_{ω₁}. Here ω is `Ordinal.omega0`, and ω₁ is the initial ordinal of ℵ₁. -/
def Hypothesis : Prop :=
  Cardinal.IsStrongLimit (Cardinal.aleph.{0} Ordinal.omega0.{0}) →
    (2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0}) <
      Cardinal.aleph.{0} (Cardinal.aleph.{0} 1).ord

-- @@ Stmt
/-- If every `2^(ℵ_n)` stays below `ℵ_ω`, then `2^(ℵ_ω)` is `ℵ_α` for a countable ordinal `α > ω`. -/
def Result : Prop :=
  (∀ n : ℕ, (2 : Cardinal.{0}) ^ Cardinal.aleph.{0} (n : Ordinal.{0}) <
      Cardinal.aleph.{0} Ordinal.omega0.{0}) →
    ∃ α : Ordinal.{0}, Ordinal.omega0.{0} < α ∧ α.card ≤ Cardinal.aleph0.{0} ∧
      (2 : Cardinal.{0}) ^ Cardinal.aleph.{0} Ordinal.omega0.{0} = Cardinal.aleph.{0} α

-- @@ Proof
theorem ex_aleph (c : Cardinal.{0}) (h : Cardinal.aleph0.{0} ≤ c) :
    ∃ o : Ordinal.{0}, c = Cardinal.aleph.{0} o := by
  first
  | exact Cardinal.exists_aleph.mp h
  | (obtain ⟨p, rfl⟩ := Cardinal.preAleph.surjective c
     have hp : Ordinal.omega0 ≤ p := by
       rw [← Cardinal.preAleph_omega0] at h
       exact Cardinal.preAleph.le_iff_le.mp h
     exact ⟨p - Ordinal.omega0, by
       rw [Cardinal.aleph_eq_preAleph, Ordinal.add_sub_cancel_of_le hp]⟩)

theorem strongLimit_of
    (h : ∀ n : ℕ, (2 : Cardinal.{0}) ^ Cardinal.aleph.{0} (n : Ordinal.{0}) <
      Cardinal.aleph.{0} Ordinal.omega0.{0}) :
    Cardinal.IsStrongLimit (Cardinal.aleph.{0} Ordinal.omega0.{0}) := by
  refine ⟨?_, ?_⟩
  · first
    | exact (Cardinal.aleph_pos _).ne'
    | exact (Cardinal.aleph0_pos.trans_le (Cardinal.aleph0_le_aleph _)).ne'
  · intro x hx
    by_cases hx0 : x < Cardinal.aleph0
    · have h2 : (2 : Cardinal.{0}) < Cardinal.aleph0 := by
        first
        | exact Cardinal.two_lt_aleph0
        | simpa using Cardinal.nat_lt_aleph0 2
      exact (Cardinal.power_lt_aleph0 h2 hx0).trans_le (Cardinal.aleph0_le_aleph _)
    · have hx1 : Cardinal.aleph0 ≤ x := not_lt.mp hx0
      obtain ⟨o, rfl⟩ := ex_aleph x hx1
      have ho : o < Ordinal.omega0 := Cardinal.aleph.lt_iff_lt.mp hx
      obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp ho
      exact h n

theorem aleph_one_eq_succ :
    Cardinal.aleph.{0} 1 = Order.succ Cardinal.aleph0.{0} := by
  first
  | exact Cardinal.succ_aleph0.symm
  | (rw [← Ordinal.succ_zero, Cardinal.aleph_succ, Cardinal.aleph_zero])
  | simp [← Cardinal.succ_aleph0]

theorem main : Hypothesis → Result := by
  intro hH hn
  have hc := hH (strongLimit_of hn)
  have h0 : Cardinal.aleph0.{0} ≤ (2 : Cardinal.{0}) ^ Cardinal.aleph.{0} Ordinal.omega0 :=
    (Cardinal.aleph0_le_aleph _).trans (Cardinal.cantor _).le
  obtain ⟨α, hα⟩ := ex_aleph _ h0
  refine ⟨α, ?_, ?_, hα⟩
  · have hcan := Cardinal.cantor (Cardinal.aleph.{0} Ordinal.omega0)
    rw [hα] at hcan
    exact Cardinal.aleph.lt_iff_lt.mp hcan
  · rw [hα] at hc
    have h1 : α < (Cardinal.aleph.{0} 1).ord := Cardinal.aleph.lt_iff_lt.mp hc
    have h2 : α.card < Cardinal.aleph.{0} 1 := Cardinal.lt_ord.mp h1
    rw [aleph_one_eq_succ] at h2
    exact Order.lt_succ_iff.mp h2
