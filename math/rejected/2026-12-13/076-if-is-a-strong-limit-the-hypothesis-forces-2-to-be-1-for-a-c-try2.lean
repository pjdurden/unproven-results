-- @@ Hyp
/-- Shelah's open ℵ_ω problem: if ℵ_ω is a strong limit cardinal, then
2^(ℵ_ω) < ℵ_{ω₁}. Here ω is `Ordinal.omega0`, and ω₁ is the initial ordinal of ℵ₁. -/
def Hypothesis : Prop :=
  Cardinal.IsStrongLimit (Cardinal.aleph.{0} Ordinal.omega0.{0}) →
    (2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0}) <
      Cardinal.aleph.{0} (Cardinal.aleph.{0} 1).ord

-- @@ Stmt
/-- If ℵ_ω is a strong limit, then 2^(ℵ_ω) = ℵ_{α+1} for some countable ordinal α. -/
def Result : Prop :=
  Cardinal.IsStrongLimit (Cardinal.aleph.{0} Ordinal.omega0.{0}) →
    ∃ α : Ordinal.{0}, α < (Cardinal.aleph.{0} 1).ord ∧
      (2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0}) =
        Cardinal.aleph.{0} (Order.succ α)

-- @@ Proof
theorem main : Hypothesis → Result := by
  intro hyp hsl
  have hlt := hyp hsl
  set κ : Cardinal.{0} := Cardinal.aleph.{0} Ordinal.omega0.{0} with hκ
  set c : Cardinal.{0} := (2 : Cardinal.{0}) ^ κ with hc
  have hκ0 : Cardinal.aleph0 ≤ κ := Cardinal.aleph0_le_aleph _
  have hκc : κ < c := Cardinal.cantor κ
  have hc0 : Cardinal.aleph0 ≤ c := hκ0.trans hκc.le
  have hcκ : c ^ κ = c := by
    rw [hc, ← Cardinal.power_mul, Cardinal.mul_eq_self hκ0]
  obtain ⟨γ, hγ⟩ := Cardinal.mem_range_aleph_iff.mpr hc0
  have hγω : γ < (Cardinal.aleph.{0} 1).ord := by
    rw [← Cardinal.aleph_lt_aleph, hγ]; exact hlt
  rcases Ordinal.zero_or_succ_or_isSuccLimit γ with h0 | ⟨β, hβ⟩ | hlim
  · exfalso
    first
    | rw [h0, Cardinal.aleph_zero] at hγ
    | simp [h0] at hγ
    have h := hκ0.trans_lt hκc
    rw [← hγ] at h
    exact lt_irrefl _ h
  · refine ⟨β, ?_, ?_⟩
    · calc β < Order.succ β := Order.lt_succ β
        _ = γ := hβ
        _ < _ := hγω
    · rw [hβ, hγ]
  · exfalso
    have h1 : γ.card < Cardinal.aleph.{0} 1 := Cardinal.lt_ord.mp hγω
    have hcard : γ.card ≤ Cardinal.aleph0 := by
      first
      | exact Order.lt_succ_iff.mp (by rw [Cardinal.succ_aleph0]; exact h1)
      | exact Order.lt_succ_iff.mp (by simpa [Cardinal.succ_aleph0] using h1)
      | exact Order.lt_succ_iff.mp
          (by rw [← Cardinal.aleph_zero, ← Cardinal.aleph_succ, Ordinal.succ_zero]; exact h1)
      | exact Order.le_of_lt_succ (by rwa [Cardinal.succ_aleph0])
    have hcne : c ≠ 0 := (Cardinal.aleph0_pos.trans_le hc0).ne'
    have hpow : c ^ γ.card ≤ c := by
      have hle : c ^ γ.card ≤ c ^ κ := by
        first
        | exact Cardinal.power_le_power_left hcne (hcard.trans hκ0)
        | exact power_le_power_left hcne (hcard.trans hκ0)
      exact hle.trans (le_of_eq hcκ)
    let f : Set.Iio γ → Cardinal.{1} := fun i => Cardinal.lift.{1} (Cardinal.aleph.{0} i.1)
    have hfl : ∀ i, f i < (fun _ : Set.Iio γ => Cardinal.lift.{1} c) i := by
      intro i
      show Cardinal.lift.{1} (Cardinal.aleph.{0} i.1) < Cardinal.lift.{1} c
      rw [Cardinal.lift_lt, ← hγ]
      exact Cardinal.aleph_lt_aleph.mpr i.2
    have hK := Cardinal.sum_lt_prod f (fun _ : Set.Iio γ => Cardinal.lift.{1} c) hfl
    have hprod : Cardinal.prod (fun _ : Set.Iio γ => Cardinal.lift.{1} c)
        ≤ Cardinal.lift.{1} c := by
      have heq : Cardinal.prod (fun _ : Set.Iio γ => Cardinal.lift.{1} c)
          = Cardinal.lift.{1} (c ^ γ.card) := by
        first
        | simp [Cardinal.prod_const, Ordinal.cardinalMk_Iio, Cardinal.lift_power]
        | simp [Cardinal.prod_const, Cardinal.lift_power]
        | rw [Cardinal.prod_const', Ordinal.cardinalMk_Iio, Cardinal.lift_power]
      rw [heq, Cardinal.lift_le]
      exact hpow
    have hsum : Cardinal.lift.{1} c ≤ Cardinal.sum f := by
      by_contra hcon0
      have hcon : Cardinal.sum f < Cardinal.lift.{1} c := not_le.mp hcon0
      obtain ⟨s, hsc, hs⟩ := Cardinal.lt_lift_iff.mp hcon
      have ht : max s Cardinal.aleph0 < c := max_lt hsc (hκ0.trans_lt hκc)
      obtain ⟨β, hβ⟩ := Cardinal.mem_range_aleph_iff.mpr (le_max_right s Cardinal.aleph0)
      have hβγ : β < γ := by
        rw [← Cardinal.aleph_lt_aleph, hβ, hγ]; exact ht
      have hsβ : Order.succ β < γ := by
        first
        | exact hlim.succ_lt hβγ
        | exact Order.IsSuccLimit.succ_lt hlim hβγ
        | exact hlim.isSuccPrelimit.succ_lt hβγ
        | exact (Order.IsSuccLimit.succ_lt_iff hlim).2 hβγ
      have h1' : f ⟨Order.succ β, hsβ⟩ ≤ Cardinal.sum f := by
        first
        | exact Cardinal.le_sum.{1, 1} f _
        | exact Cardinal.le_sum (f := f) _
      have h2 : Cardinal.aleph.{0} (Order.succ β) ≤ max s Cardinal.aleph0 := by
        have h3 : Cardinal.lift.{1} (Cardinal.aleph.{0} (Order.succ β))
            ≤ Cardinal.lift.{1} s := by
          rw [hs]; exact h1'
        exact (Cardinal.lift_le.mp h3).trans (le_max_left _ _)
      rw [← hβ, Cardinal.aleph_le_aleph] at h2
      exact absurd h2 (not_le.mpr (Order.lt_succ β))
    exact lt_irrefl _ ((hsum.trans_lt hK).trans_le hprod)
