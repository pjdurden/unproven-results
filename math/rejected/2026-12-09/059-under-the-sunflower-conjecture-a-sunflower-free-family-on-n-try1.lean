-- @@ Hyp
/-- A family `S` of finite sets is a sunflower if every two distinct members
have the same intersection (the kernel `Y`). -/
def IsSunflowerFamily (S : Finset (Finset ℕ)) : Prop :=
  ∃ Y : Finset ℕ, ∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∩ B = Y

/-- Erdős–Rado sunflower conjecture: for each `r` there is a constant `C`
such that every family of more than `C ^ k` distinct `k`-element sets
contains `r` distinct sets that form a sunflower. -/
def Hypothesis : Prop :=
  ∀ r : ℕ, ∃ C : ℕ, ∀ k : ℕ, ∀ F : Finset (Finset ℕ),
    (∀ A ∈ F, A.card = k) → C ^ k < F.card →
      ∃ S : Finset (Finset ℕ), S ⊆ F ∧ S.card = r ∧ IsSunflowerFamily S

-- @@ Stmt
/-- For every `r` there is a constant `C` such that every family `F` of `k`-subsets of
`{0, ..., n-1}` with no `r`-sunflower satisfies
`|F| * choose k j ≤ choose n j * C^(k-j)` for all `j ≤ k`. -/
def Result : Prop :=
  ∀ r : ℕ, ∃ C : ℕ, ∀ n k j : ℕ, j ≤ k → ∀ F : Finset (Finset ℕ),
    F ⊆ (Finset.range n).powersetCard k →
    (∀ S ⊆ F, S.card = r → ¬ IsSunflowerFamily S) →
    F.card * k.choose j ≤ n.choose j * C ^ (k - j)

-- @@ Proof
theorem link_card_le (r C : ℕ)
    (hC : ∀ k : ℕ, ∀ F : Finset (Finset ℕ),
      (∀ A ∈ F, A.card = k) → C ^ k < F.card →
        ∃ S : Finset (Finset ℕ), S ⊆ F ∧ S.card = r ∧ IsSunflowerFamily S)
    (k : ℕ) (F : Finset (Finset ℕ)) (hk : ∀ A ∈ F, A.card = k)
    (hF : ∀ S ⊆ F, S.card = r → ¬ IsSunflowerFamily S)
    (Y : Finset ℕ) :
    (F.filter (fun A => Y ⊆ A)).card ≤ C ^ (k - Y.card) := by
  have hinj : Set.InjOn (fun A : Finset ℕ => A \ Y) ↑(F.filter (fun A => Y ⊆ A)) := by
    intro A hA B hB hAB
    have hA' : Y ⊆ A := (Finset.mem_filter.mp (Finset.mem_coe.mp hA)).2
    have hB' : Y ⊆ B := (Finset.mem_filter.mp (Finset.mem_coe.mp hB)).2
    have hAB' : A \ Y = B \ Y := hAB
    calc A = (A \ Y) ∪ Y := (Finset.sdiff_union_of_subset hA').symm
      _ = (B \ Y) ∪ Y := by rw [hAB']
      _ = B := Finset.sdiff_union_of_subset hB'
  rw [← Finset.card_image_of_injOn hinj]
  by_contra hlt
  push_neg at hlt
  have hLk : ∀ B ∈ (F.filter (fun A => Y ⊆ A)).image (fun A => A \ Y),
      B.card = k - Y.card := by
    intro B hB
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hB
    have hA' := Finset.mem_filter.mp hA
    have h1 : (A \ Y).card + Y.card = A.card := by
      first
        | exact Finset.card_sdiff_add_card_eq_card hA'.2
        | (rw [Finset.card_sdiff hA'.2]; have := Finset.card_le_card hA'.2; omega)
    have h2 := hk A hA'.1
    show (A \ Y).card = k - Y.card
    omega
  obtain ⟨S, hSL, hSr, hSun⟩ := hC (k - Y.card) _ hLk hlt
  unfold IsSunflowerFamily at hSun
  obtain ⟨Z, hZ⟩ := hSun
  have hdisj : ∀ B ∈ S, Disjoint B Y := by
    intro B hB
    obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp (hSL hB)
    exact Finset.disjoint_left.mpr (fun x hx => (Finset.mem_sdiff.mp hx).2)
  have hinj2 : Set.InjOn (fun B : Finset ℕ => B ∪ Y) ↑S := by
    intro B hB B' hB' h
    have h' : B ∪ Y = B' ∪ Y := h
    have dB := Finset.disjoint_left.mp (hdisj B (Finset.mem_coe.mp hB))
    have dB' := Finset.disjoint_left.mp (hdisj B' (Finset.mem_coe.mp hB'))
    ext x
    constructor
    · intro hx
      have hx2 : x ∈ B' ∪ Y := by rw [← h']; exact Finset.mem_union_left Y hx
      rcases Finset.mem_union.mp hx2 with h3 | h3
      · exact h3
      · exact absurd h3 (dB hx)
    · intro hx
      have hx2 : x ∈ B ∪ Y := by rw [h']; exact Finset.mem_union_left Y hx
      rcases Finset.mem_union.mp hx2 with h3 | h3
      · exact h3
      · exact absurd h3 (dB' hx)
  have hsub : S.image (fun B => B ∪ Y) ⊆ F := by
    intro A' hA'
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA'
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp (hSL hB)
    have hA2 := Finset.mem_filter.mp hA
    show A \ Y ∪ Y ∈ F
    rw [Finset.sdiff_union_of_subset hA2.2]
    exact hA2.1
  have hcard : (S.image (fun B => B ∪ Y)).card = r := by
    rw [Finset.card_image_of_injOn hinj2, hSr]
  have hsun : IsSunflowerFamily (S.image (fun B => B ∪ Y)) := by
    unfold IsSunflowerFamily
    refine ⟨Z ∪ Y, ?_⟩
    intro A1 hA1 A2 hA2 hne
    obtain ⟨B1, hB1, rfl⟩ := Finset.mem_image.mp hA1
    obtain ⟨B2, hB2, rfl⟩ := Finset.mem_image.mp hA2
    have hne' : B1 ≠ B2 := fun h => hne (congrArg (fun B => B ∪ Y) h)
    have hZ12 := hZ B1 hB1 B2 hB2 hne'
    show (B1 ∪ Y) ∩ (B2 ∪ Y) = Z ∪ Y
    rw [← hZ12]
    ext x
    simp only [Finset.mem_inter, Finset.mem_union]
    tauto
  exact hF _ hsub hcard hsun

theorem main : Hypothesis → Result := by
  unfold Hypothesis Result
  intro hH r
  obtain ⟨C, hC⟩ := hH r
  refine ⟨C, ?_⟩
  intro n k j hjk F hFsub hF
  have hFk : ∀ A ∈ F, A.card = k := fun A hA => (Finset.mem_powersetCard.mp (hFsub hA)).2
  have hFn : ∀ A ∈ F, A ⊆ Finset.range n :=
    fun A hA => (Finset.mem_powersetCard.mp (hFsub hA)).1
  have hleft : ∀ A ∈ F,
      (((Finset.range n).powersetCard j).filter (fun Y => Y ⊆ A)).card = k.choose j := by
    intro A hA
    have h : ((Finset.range n).powersetCard j).filter (fun Y => Y ⊆ A) = A.powersetCard j := by
      ext Y
      simp only [Finset.mem_filter, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨_, h2⟩, h3⟩
        exact ⟨h3, h2⟩
      · rintro ⟨h3, h2⟩
        exact ⟨⟨h3.trans (hFn A hA), h2⟩, h3⟩
    rw [h, Finset.card_powersetCard, hFk A hA]
  have hdc : ∑ A ∈ F, (((Finset.range n).powersetCard j).filter (fun Y => Y ⊆ A)).card
      = ∑ Y ∈ (Finset.range n).powersetCard j, (F.filter (fun A => Y ⊆ A)).card := by
    first
      | exact Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
          (r := fun A Y => Y ⊆ A) (s := F) (t := (Finset.range n).powersetCard j)
      | (simp only [Finset.card_filter]; exact Finset.sum_comm)
  calc F.card * k.choose j
      = ∑ A ∈ F, (((Finset.range n).powersetCard j).filter (fun Y => Y ⊆ A)).card :=
        (Finset.sum_const_nat hleft).symm
    _ = ∑ Y ∈ (Finset.range n).powersetCard j, (F.filter (fun A => Y ⊆ A)).card := hdc
    _ ≤ ∑ Y ∈ (Finset.range n).powersetCard j, C ^ (k - j) := by
        apply Finset.sum_le_sum
        intro Y hY
        have hYc := (Finset.mem_powersetCard.mp hY).2
        have h := link_card_le r C hC k F hFk hF Y
        rw [hYc] at h
        exact h
    _ = n.choose j * C ^ (k - j) := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, Finset.card_range]

theorem reverse : Result → Hypothesis := by
  unfold Hypothesis Result
  intro hR r
  obtain ⟨C, hC⟩ := hR r
  refine ⟨C, ?_⟩
  intro k F hk hlt
  by_contra hno
  have hF : ∀ S ⊆ F, S.card = r → ¬ IsSunflowerFamily S := by
    intro S hS hSr hSun
    exact hno ⟨S, hS, hSr, hSun⟩
  have hsub : F ⊆ (Finset.range ((F.biUnion id).sup id + 1)).powersetCard k := by
    intro A hA
    rw [Finset.mem_powersetCard]
    refine ⟨?_, hk A hA⟩
    intro x hx
    rw [Finset.mem_range]
    have hx' : x ∈ F.biUnion id := Finset.mem_biUnion.mpr ⟨A, hA, hx⟩
    have h := Finset.le_sup (f := id) hx'
    exact Nat.lt_succ_of_le h
  have h := hC ((F.biUnion id).sup id + 1) k 0 (Nat.zero_le k) F hsub hF
  simp only [Nat.choose_zero_right, mul_one, one_mul, Nat.sub_zero] at h
  first
    | omega
    | exact absurd h (not_le.mpr hlt)
