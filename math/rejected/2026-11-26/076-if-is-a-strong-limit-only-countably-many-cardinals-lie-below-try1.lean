-- @@ Hyp
/-- Shelah's open ℵ_ω problem: if ℵ_ω is a strong limit cardinal, then
2^(ℵ_ω) < ℵ_{ω₁}. Here ω is `Ordinal.omega0`, and ω₁ is the initial ordinal of ℵ₁. -/
def Hypothesis : Prop :=
  Cardinal.IsStrongLimit (Cardinal.aleph.{0} Ordinal.omega0.{0}) →
    (2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0}) <
      Cardinal.aleph.{0} (Cardinal.aleph.{0} 1).ord

-- @@ Stmt
/-- If ℵ_ω is a strong limit cardinal, then only countably many cardinals
(finite or infinite) lie strictly below 2^(ℵ_ω). -/
def Result : Prop :=
  Cardinal.IsStrongLimit (Cardinal.aleph.{0} Ordinal.omega0.{0}) →
    (Set.Iio ((2 : Cardinal.{0}) ^ Cardinal.aleph.{0} Ordinal.omega0.{0})).Countable

-- @@ Proof
theorem iio_ord_countable (p : Ordinal.{0}) (hp : p.card ≤ Cardinal.aleph0.{0}) :
    (Set.Iio p).Countable := by
  first
  | (rw [← Cardinal.le_aleph0_iff_set_countable, Ordinal.mk_Iio_ordinal]
     exact Cardinal.lift_le_aleph0.2 hp)
  | (rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Iio_ordinal]
     exact Cardinal.lift_le_aleph0.2 hp)
  | (rw [← Cardinal.le_aleph0_iff_set_countable]; simpa using hp)
  | (have hc : Countable p.toType :=
       Cardinal.mk_le_aleph0_iff.1 (by rw [Ordinal.mk_toType]; exact hp)
     exact Set.countable_coe_iff.1 ((Ordinal.enumIsoToType p).toEquiv.injective.countable))

theorem aleph0_lt_aleph_one' : Cardinal.aleph0.{0} < Cardinal.aleph.{0} 1 := by
  first
  | exact Cardinal.aleph0_lt_aleph_one
  | simpa using (Cardinal.aleph_lt_aleph.2 (zero_lt_one : (0 : Ordinal.{0}) < 1))

theorem omega0_add_omega1 :
    Ordinal.omega0.{0} + (Cardinal.aleph.{0} 1).ord = (Cardinal.aleph.{0} 1).ord := by
  have hA := aleph0_lt_aleph_one'
  have hlt : Ordinal.omega0.{0} < (Cardinal.aleph.{0} 1).ord := by
    rw [Cardinal.lt_ord, Ordinal.card_omega0]; exact hA
  have hmul : Ordinal.omega0.{0} * Ordinal.omega0.{0} ≤ (Cardinal.aleph.{0} 1).ord := by
    apply le_of_lt
    rw [Cardinal.lt_ord, Ordinal.card_mul, Ordinal.card_omega0, Cardinal.aleph0_mul_aleph0]
    exact hA
  first
  | exact Ordinal.add_eq_right_iff_mul_omega0_le.2 hmul
  | exact (Ordinal.principal_add_iff_add_left_eq_self.1
      (Cardinal.principal_add_ord (Cardinal.aleph0_le_aleph 1)) _ hlt)

theorem main : Hypothesis → Result := by
  intro hH hsl
  have h := hH hsl
  have h1 : Cardinal.preAleph.symm ((2 : Cardinal.{0}) ^ Cardinal.aleph.{0} Ordinal.omega0.{0})
      < Ordinal.omega0.{0} + (Cardinal.aleph.{0} 1).ord := by
    have h2 := Cardinal.preAleph.symm.lt_iff_lt.2 h
    first
    | (rwa [Cardinal.aleph_eq_preAleph ((Cardinal.aleph.{0} 1).ord),
        OrderIso.symm_apply_apply] at h2)
    | (simpa [Cardinal.aleph_eq_preAleph ((Cardinal.aleph.{0} 1).ord)] using h2)
    | (change _ < Cardinal.preAleph.symm
          (Cardinal.preAleph (Ordinal.omega0.{0} + (Cardinal.aleph.{0} 1).ord)) at h2
       simpa using h2)
  rw [omega0_add_omega1] at h1
  have hc := Cardinal.lt_ord.1 h1
  have hc' : (Cardinal.preAleph.symm
      ((2 : Cardinal.{0}) ^ Cardinal.aleph.{0} Ordinal.omega0.{0})).card
        ≤ Cardinal.aleph0.{0} := by
    first
    | (rw [← Cardinal.succ_aleph0] at hc; exact Order.lt_succ_iff.1 hc)
    | exact Order.le_of_lt_succ (by rwa [Cardinal.succ_aleph0])
  refine ((iio_ord_countable _ hc').image Cardinal.preAleph).mono ?_
  intro c hc2
  refine ⟨Cardinal.preAleph.symm c, ?_, by simp⟩
  exact Cardinal.preAleph.symm.lt_iff_lt.2 hc2
