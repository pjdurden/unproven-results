-- @@ Hyp
/-- Shelah's open ℵ_ω problem: if ℵ_ω is a strong limit cardinal, then
2^(ℵ_ω) < ℵ_{ω₁}. Here ω is `Ordinal.omega0`, and ω₁ is the initial ordinal of ℵ₁. -/
def Hypothesis : Prop :=
  Cardinal.IsStrongLimit (Cardinal.aleph.{0} Ordinal.omega0.{0}) →
    (2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0}) <
      Cardinal.aleph.{0} (Cardinal.aleph.{0} 1).ord

-- @@ Stmt
/-- If ℵ_ω is a strong limit, then only countably many cardinals lie below 2^(ℵ_ω),
and 2^(ℵ_ω) is a regular successor cardinal λ⁺ with λ ≥ ℵ_ω. -/
def Result : Prop :=
  Cardinal.IsStrongLimit (Cardinal.aleph.{0} Ordinal.omega0.{0}) →
    (Set.Iio ((2 : Cardinal.{0}) ^ Cardinal.aleph.{0} Ordinal.omega0.{0})).Countable ∧
    ∃ l : Cardinal.{0}, Cardinal.aleph.{0} Ordinal.omega0.{0} ≤ l ∧
      (2 : Cardinal.{0}) ^ Cardinal.aleph.{0} Ordinal.omega0.{0} = Order.succ l ∧
      Cardinal.IsRegular (Order.succ l)

-- @@ Proof
theorem aleph_strictMono' : StrictMono (fun o : Ordinal.{0} => Cardinal.aleph.{0} o) :=
  Cardinal.aleph.strictMono

theorem aleph_lt_iff' {a b : Ordinal.{0}} :
    Cardinal.aleph.{0} a < Cardinal.aleph.{0} b ↔ a < b :=
  aleph_strictMono'.lt_iff_lt

theorem exists_aleph' {c : Cardinal.{0}} (h : Cardinal.aleph0.{0} ≤ c) :
    ∃ o : Ordinal.{0}, c = Cardinal.aleph.{0} o := by
  obtain ⟨o, ho⟩ := Cardinal.mem_range_aleph_iff.mpr h
  exact ⟨o, ho.symm⟩

theorem aleph_succ' (β : Ordinal.{0}) :
    Cardinal.aleph.{0} (Order.succ β) = Order.succ (Cardinal.aleph.{0} β) := by
  apply le_antisymm
  · have h0 : Cardinal.aleph0.{0} ≤ Order.succ (Cardinal.aleph.{0} β) :=
      le_trans (Cardinal.aleph0_le_aleph β) (Order.le_succ _)
    obtain ⟨γ, hγ⟩ := exists_aleph' h0
    have hlt : Cardinal.aleph.{0} β < Cardinal.aleph.{0} γ := by
      rw [← hγ]
      exact Order.lt_succ _
    have hβγ : β < γ := aleph_lt_iff'.mp hlt
    rw [hγ]
    exact aleph_strictMono'.monotone (Order.succ_le_of_lt hβγ)
  · exact Order.succ_le_of_lt (aleph_lt_iff'.mpr (Order.lt_succ β))

theorem omega1_card_le {δ : Ordinal.{0}} (hδ : δ < (Cardinal.aleph.{0} 1).ord) :
    δ.card ≤ Cardinal.aleph0.{0} := by
  have h1 : δ.card < Cardinal.aleph.{0} 1 := Cardinal.lt_ord.mp hδ
  have h2 : Cardinal.aleph.{0} 1 = Order.succ Cardinal.aleph0.{0} :=
    Cardinal.succ_aleph0.symm
  rw [h2] at h1
  exact Order.lt_succ_iff.mp h1

theorem iio_countable {δ : Ordinal.{0}} (hδ : δ.card ≤ Cardinal.aleph0.{0}) :
    (Set.Iio δ).Countable := by
  have hc : Cardinal.mk (Set.Iio δ) ≤ Cardinal.aleph0 := by
    rw [Ordinal.cardinalMk_Iio]
    exact Cardinal.lift_le_aleph0.mpr hδ
  exact Cardinal.le_aleph0_iff_set_countable.mp hc

theorem iio_aleph_countable {δ : Ordinal.{0}} (hδ : (Set.Iio δ).Countable) :
    (Set.Iio (Cardinal.aleph.{0} δ)).Countable := by
  have hsub : Set.Iio (Cardinal.aleph.{0} δ) ⊆
      Set.range (fun n : ℕ => (n : Cardinal.{0})) ∪
        (fun o : Ordinal.{0} => Cardinal.aleph.{0} o) '' Set.Iio δ := by
    intro κ hκ
    by_cases h : κ < Cardinal.aleph0
    · left
      obtain ⟨n, rfl⟩ := Cardinal.lt_aleph0.mp h
      exact ⟨n, rfl⟩
    · right
      obtain ⟨o, rfl⟩ := exists_aleph' (not_lt.mp h)
      refine ⟨o, ?_, rfl⟩
      exact aleph_lt_iff'.mp (Set.mem_Iio.mp hκ)
  exact ((Set.countable_range _).union (hδ.image _)).mono hsub

theorem not_limit_case (A : Cardinal.{0}) (hA : Cardinal.aleph0 ≤ A) (δ : Ordinal.{0})
    (hP : (2 : Cardinal.{0}) ^ A = Cardinal.aleph.{0} δ)
    (hc : (Set.Iio δ).Countable) (h0 : δ ≠ 0)
    (hs : ∀ β, δ ≠ Order.succ β) : False := by
  have hpos : (0 : Ordinal.{0}) < δ := pos_iff_ne_zero.mpr h0
  obtain ⟨h, hh⟩ := hc.exists_eq_range ⟨0, hpos⟩
  have hmem : ∀ x, x < δ → ∃ n, h n = x := by
    intro x hx
    have : x ∈ Set.range h := by
      rw [← hh]
      exact hx
    exact this
  have hmem' : ∀ n, h n < δ := by
    intro n
    have : h n ∈ Set.Iio δ := by
      rw [hh]
      exact Set.mem_range_self n
    exact this
  have hf : ∀ n, Cardinal.aleph.{0} (h n) < Cardinal.aleph.{0} δ :=
    fun n => aleph_lt_iff'.mpr (hmem' n)
  have hsum_lt : Cardinal.sum (fun m => Cardinal.aleph.{0} (h m)) <
      Cardinal.prod (fun _ : ℕ => Cardinal.aleph.{0} δ) :=
    Cardinal.sum_lt_prod _ _ hf
  have hprod : Cardinal.prod (fun _ : ℕ => Cardinal.aleph.{0} δ) =
      Cardinal.aleph.{0} δ ^ Cardinal.aleph0.{0} := by
    simp
  have hpow2 : ((2 : Cardinal.{0}) ^ A) ^ Cardinal.aleph0.{0} = (2 : Cardinal.{0}) ^ A := by
    rw [← Cardinal.power_mul, Cardinal.mul_aleph0_eq hA]
  have hpow : Cardinal.aleph.{0} δ ^ Cardinal.aleph0.{0} ≤ Cardinal.aleph.{0} δ := by
    rw [← hP]
    exact le_of_eq hpow2
  have hle_sum : ∀ n, Cardinal.aleph.{0} (h n) ≤
      Cardinal.sum (fun m => Cardinal.aleph.{0} (h m)) :=
    fun n => Cardinal.le_sum (fun m => Cardinal.aleph.{0} (h m)) n
  have hle : Cardinal.aleph.{0} δ ≤ Cardinal.sum (fun m => Cardinal.aleph.{0} (h m)) := by
    by_contra hlt
    have hlt' : Cardinal.sum (fun m => Cardinal.aleph.{0} (h m)) < Cardinal.aleph.{0} δ :=
      not_le.mp hlt
    by_cases h1 : Cardinal.sum (fun m => Cardinal.aleph.{0} (h m)) < Cardinal.aleph0
    · obtain ⟨n, hn⟩ := hmem 0 hpos
      have h2 := hle_sum n
      have h3 : Cardinal.aleph.{0} (h n) = Cardinal.aleph0 := by
        rw [hn]
        exact Cardinal.aleph_zero
      rw [h3] at h2
      exact absurd h1 (not_lt.mpr h2)
    · obtain ⟨γ, hγ⟩ := exists_aleph' (not_lt.mp h1)
      rw [hγ] at hlt'
      have hγδ : γ < δ := aleph_lt_iff'.mp hlt'
      have hsucc : Order.succ γ < δ :=
        lt_of_le_of_ne (Order.succ_le_of_lt hγδ) (fun e => hs γ e.symm)
      obtain ⟨n, hn⟩ := hmem _ hsucc
      have h2 := hle_sum n
      rw [hγ, hn] at h2
      have h3 : Cardinal.aleph.{0} γ < Cardinal.aleph.{0} (Order.succ γ) :=
        aleph_lt_iff'.mpr (Order.lt_succ γ)
      exact absurd h2 (not_le.mpr h3)
  have h4 : Cardinal.aleph.{0} δ < Cardinal.aleph.{0} δ ^ Cardinal.aleph0.{0} := by
    rw [← hprod]
    exact lt_of_le_of_lt hle hsum_lt
  exact lt_irrefl _ (lt_of_lt_of_le h4 hpow)

theorem main : Hypothesis → Result := by
  intro hyp hsl
  have hlt := hyp hsl
  have hA : Cardinal.aleph0.{0} ≤ Cardinal.aleph.{0} Ordinal.omega0.{0} :=
    Cardinal.aleph0_le_aleph _
  have hAP : Cardinal.aleph.{0} Ordinal.omega0.{0} <
      (2 : Cardinal.{0}) ^ Cardinal.aleph.{0} Ordinal.omega0.{0} := Cardinal.cantor _
  have hP0 : Cardinal.aleph0.{0} ≤ (2 : Cardinal.{0}) ^ Cardinal.aleph.{0} Ordinal.omega0.{0} :=
    le_trans hA hAP.le
  obtain ⟨δ, hδ⟩ := exists_aleph' hP0
  have hδlt : δ < (Cardinal.aleph.{0} 1).ord := by
    have h' := hlt
    rw [hδ] at h'
    exact aleph_lt_iff'.mp h'
  have hcnt : (Set.Iio δ).Countable := iio_countable (omega1_card_le hδlt)
  refine ⟨?_, ?_⟩
  · rw [hδ]
    exact iio_aleph_countable hcnt
  · by_cases h0 : δ = 0
    · exfalso
      have e0 : Cardinal.aleph.{0} δ = Cardinal.aleph0 := by
        rw [h0]
        exact Cardinal.aleph_zero
      rw [hδ, e0] at hAP
      exact absurd hA (not_le.mpr hAP)
    by_cases hs : ∃ β, δ = Order.succ β
    · obtain ⟨β, hβ⟩ := hs
      have e1 : Cardinal.aleph.{0} δ = Order.succ (Cardinal.aleph.{0} β) := by
        rw [hβ]
        exact aleph_succ' β
      rw [e1] at hδ
      refine ⟨Cardinal.aleph.{0} β, ?_, hδ,
        Cardinal.isRegular_succ (Cardinal.aleph0_le_aleph β)⟩
      rw [hδ] at hAP
      exact Order.lt_succ_iff.mp hAP
    · exfalso
      have hs' : ∀ β, δ ≠ Order.succ β := fun β e => hs ⟨β, e⟩
      exact not_limit_case _ hA δ hδ hcnt h0 hs'
