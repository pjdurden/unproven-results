-- @@ Hyp
/-- Shelah's open ℵ_ω problem: if ℵ_ω is a strong limit cardinal, then
2^(ℵ_ω) < ℵ_{ω₁}. Here ω is `Ordinal.omega0`, and ω₁ is the initial ordinal of ℵ₁. -/
def Hypothesis : Prop :=
  Cardinal.IsStrongLimit (Cardinal.aleph.{0} Ordinal.omega0.{0}) →
    (2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0}) <
      Cardinal.aleph.{0} (Cardinal.aleph.{0} 1).ord

-- @@ Stmt
/-- If aleph_omega is a strong limit and X has size aleph_omega, then no infinite subgroup H
of the symmetric group of X is covered by an increasing system of subgroups of size
less than H, indexed by a preorder of size less than H in which countable sets are bounded. -/
def Result : Prop :=
  Cardinal.IsStrongLimit (Cardinal.aleph.{0} Ordinal.omega0.{0}) →
    ∀ (X : Type), Cardinal.mk X = Cardinal.aleph.{0} Ordinal.omega0.{0} →
    ∀ (H : Subgroup (Equiv.Perm X)), Infinite H →
    ∀ (I : Type) [Preorder I],
      (∀ s : Set I, s.Countable → BddAbove s) →
      Cardinal.mk I < Cardinal.mk H →
    ∀ (K : I → Subgroup (Equiv.Perm X)), Monotone K →
      (∀ i, Cardinal.mk (K i) < Cardinal.mk H) →
      ∃ h ∈ H, ∀ i, h ∉ K i

-- @@ Proof
/-- An ordinal below omega_1 has only countably many predecessors. -/
theorem countable_Iio_of_lt (β : Ordinal.{0})
    (h : β < (Cardinal.aleph.{0} 1).ord) : (Set.Iio β).Countable := by
  have hc : β.card ≤ Cardinal.aleph0.{0} := by
    have h1 : β.card < Cardinal.aleph.{0} 1 := Cardinal.lt_ord.1 h
    have h2 : Cardinal.aleph.{0} 1 = Order.succ Cardinal.aleph0.{0} := by
      first
      | exact Cardinal.succ_aleph0.symm
      | (rw [← Cardinal.aleph_zero, ← Cardinal.aleph_succ]; simp)
    rw [h2] at h1
    exact Order.lt_succ_iff.1 h1
  revert hc
  first
  | refine Ordinal.inductionOn β ?_
    intro α r _ hc
    have hα : Cardinal.mk α ≤ Cardinal.aleph0.{0} := by
      first
      | exact hc
      | (rw [Ordinal.card_type] at hc; exact hc)
      | simpa using hc
    haveI : Countable α := Cardinal.mk_le_aleph0_iff.1 hα
    have hsub : Set.Iio (Ordinal.type r) ⊆ Set.range (fun a : α => Ordinal.typein r a) := by
      intro o ho
      have ho' : o < Ordinal.type r := Set.mem_Iio.1 ho
      first
      | exact Ordinal.typein_surj r ho'
      | exact (Ordinal.mem_range_typein_iff r).2 ho'
      | exact ⟨Ordinal.enum r ⟨o, ho'⟩, Ordinal.typein_enum r ho'⟩
    exact (Set.countable_range _).mono hsub
  | intro hc
    haveI : Countable β.ToType := Cardinal.mk_le_aleph0_iff.1 (by simpa using hc)
    exact Set.countable_coe_iff.1 (Ordinal.ToType.mk (o := β)).toEquiv.injective.countable
  | intro hc
    haveI : Countable β.toType := Cardinal.mk_le_aleph0_iff.1 (by simpa using hc)
    exact Set.countable_coe_iff.1 (Ordinal.enumIsoToType β).toEquiv.injective.countable

/-- A family of cardinals below some infinite cardinal less than aleph_(omega_1) is
dominated by countably many of its members. -/
theorem countable_reps {ι : Type} (c : ι → Cardinal.{0}) (μ : Cardinal.{0})
    (hμ0 : Cardinal.aleph0.{0} ≤ μ)
    (hμ : μ < Cardinal.aleph.{0} (Cardinal.aleph.{0} 1).ord)
    (hc : ∀ i, c i < μ) :
    ∃ s : Set ι, s.Countable ∧ ∀ i, ∃ j ∈ s, c i ≤ c j := by
  obtain ⟨α, hα⟩ := Cardinal.mem_range_aleph_iff.2 hμ0
  have hα1 : α < (Cardinal.aleph.{0} 1).ord := by
    rw [← hα] at hμ
    exact Cardinal.aleph_lt_aleph.1 hμ
  have hsub : Set.range c ⊆
      Set.range (fun n : ℕ => (n : Cardinal.{0})) ∪
        (fun γ : Ordinal.{0} => Cardinal.aleph.{0} γ) '' Set.Iio α := by
    rintro _ ⟨i, rfl⟩
    by_cases h : c i < Cardinal.aleph0.{0}
    · obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.1 h
      exact Or.inl ⟨n, hn.symm⟩
    · obtain ⟨γ, hγ⟩ := Cardinal.mem_range_aleph_iff.2 (not_lt.1 h)
      have h3 : c i < μ := hc i
      rw [← hγ, ← hα] at h3
      have h4 : γ < α := Cardinal.aleph_lt_aleph.1 h3
      exact Or.inr ⟨γ, h4, hγ⟩
  have hcount : (Set.range c).Countable :=
    ((Set.countable_range (fun n : ℕ => (n : Cardinal.{0}))).union
      ((countable_Iio_of_lt α hα1).image
        (fun γ : Ordinal.{0} => Cardinal.aleph.{0} γ))).mono hsub
  haveI : Countable (Set.range c) := hcount.to_subtype
  have hg : ∀ x : Set.range c, ∃ i, c i = x.1 := fun x => x.2
  choose g hg' using hg
  refine ⟨Set.range g, Set.countable_range g, fun i => ?_⟩
  refine ⟨g ⟨c i, ⟨i, rfl⟩⟩, ⟨_, rfl⟩, ?_⟩
  exact (hg' ⟨c i, ⟨i, rfl⟩⟩).ge

theorem main : Hypothesis → Result := by
  intro hyp
  unfold Result
  intro hsl X hX H hinf I _ hdir hI K hmono hK
  haveI hXinf : Infinite X := by
    rw [Cardinal.infinite_iff, hX]
    exact Cardinal.aleph0_le_aleph _
  have hH0 : Cardinal.aleph0.{0} ≤ Cardinal.mk H := Cardinal.infinite_iff.1 hinf
  -- Step 1: the hypothesis bounds the size of H
  have hH1 : Cardinal.mk H < Cardinal.aleph.{0} (Cardinal.aleph.{0} 1).ord := by
    have h1 : Cardinal.mk H ≤ Cardinal.mk (Equiv.Perm X) :=
      Cardinal.mk_le_of_injective (f := fun h : H => (h : Equiv.Perm X))
        Subtype.val_injective
    have h2 : Cardinal.mk (Equiv.Perm X) =
        (2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0}) := by
      rw [Cardinal.mk_perm_eq_two_power, hX]
    exact lt_of_le_of_lt (h1.trans h2.le) (hyp hsl)
  -- Steps 2 to 4: countably many indices dominate all sizes
  obtain ⟨s, hs, hsr⟩ :=
    countable_reps (fun i => Cardinal.mk (K i)) (Cardinal.mk H) hH0 hH1 hK
  -- Step 5: a single index dominates all sizes
  obtain ⟨j, hj⟩ := hdir s hs
  have hle : ∀ i, Cardinal.mk (K i) ≤ Cardinal.mk (K j) := by
    intro i
    obtain ⟨k, hk, hik⟩ := hsr i
    have hik' : Cardinal.mk (K i) ≤ Cardinal.mk (K k) := hik
    have hkj : K k ≤ K j := hmono (hj hk)
    have hkj' : Cardinal.mk (K k) ≤ Cardinal.mk (K j) :=
      Cardinal.mk_le_of_injective
        (f := fun x : K k => (⟨x.1, hkj x.2⟩ : K j))
        (fun a b hab => Subtype.ext (congrArg (fun z : K j => z.1) hab))
    exact hik'.trans hkj'
  -- Step 6: counting
  by_contra hcon
  have hcov : ∀ h : H, ∃ i, (h : Equiv.Perm X) ∈ K i := by
    intro h
    by_contra hn
    exact hcon ⟨h.1, h.2, fun i hi => hn ⟨i, hi⟩⟩
  choose t ht using hcov
  have hb1 : Cardinal.mk H ≤ Cardinal.mk (Sigma (fun i : I => ↥(K i))) :=
    Cardinal.mk_le_of_injective
      (f := fun h : H => (⟨t h, ⟨h.1, ht h⟩⟩ : Sigma (fun i : I => ↥(K i))))
      (fun a b hab => Subtype.ext
        (congrArg (fun z : Sigma (fun i : I => ↥(K i)) => (z.2 : Equiv.Perm X)) hab))
  have hb2 : Cardinal.mk (Sigma (fun i : I => ↥(K i))) ≤
      Cardinal.mk I * Cardinal.mk (K j) := by
    rw [Cardinal.mk_sigma]
    refine (Cardinal.sum_le_sum _ (fun _ : I => Cardinal.mk (K j)) hle).trans ?_
    first
    | exact (Cardinal.sum_const' _ _).le
    | simp
  have hlt : Cardinal.mk I * Cardinal.mk (K j) < Cardinal.mk H :=
    Cardinal.mul_lt_of_lt hH0 hI (hK j)
  exact absurd (hb1.trans hb2) (not_le.2 hlt)
