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
/-- Density lemma: an `r`-sunflower-free family of `k`-subsets of
`{0, ..., n-1}` has at most a `2^(-j)` fraction of the layer whenever
`j ≤ k` and `n ≥ k + M * j`, for a constant `M` depending only on `r`. -/
def Result : Prop :=
  ∀ r : ℕ, ∃ M : ℕ, ∀ n k j : ℕ, ∀ F : Finset (Finset ℕ),
    (∀ A ∈ F, A ⊆ Finset.range n ∧ A.card = k) →
    (∀ S ⊆ F, S.card = r → ¬ IsSunflowerFamily S) →
    j ≤ k → k + M * j ≤ n →
    F.card * 2 ^ j ≤ n.choose k

-- @@ Proof
theorem link_bound (r C : ℕ)
    (hC : ∀ k : ℕ, ∀ F : Finset (Finset ℕ),
      (∀ A ∈ F, A.card = k) → C ^ k < F.card →
        ∃ S : Finset (Finset ℕ), S ⊆ F ∧ S.card = r ∧ IsSunflowerFamily S)
    (F : Finset (Finset ℕ)) (k j : ℕ)
    (hFk : ∀ A ∈ F, A.card = k)
    (hfree : ∀ S ⊆ F, S.card = r → ¬ IsSunflowerFamily S)
    (X : Finset ℕ) (hX : X.card = k - j) (hjk : j ≤ k) :
    (F.filter (fun A => X ⊆ A)).card ≤ C ^ j := by
  obtain ⟨G, hG⟩ : ∃ G : Finset (Finset ℕ), G = F.filter (fun A => X ⊆ A) := ⟨_, rfl⟩
  rw [← hG]
  have memG : ∀ A, A ∈ G ↔ A ∈ F ∧ X ⊆ A := by
    intro A
    rw [hG, Finset.mem_filter]
  by_contra hlt0
  have hlt : C ^ j < G.card := Nat.lt_of_not_le hlt0
  have hinj : Set.InjOn (fun A : Finset ℕ => A \ X) (G : Set (Finset ℕ)) := by
    intro A hA B hB hAB
    have hA' : X ⊆ A := ((memG A).1 hA).2
    have hB' : X ⊆ B := ((memG B).1 hB).2
    have hAB' : A \ X = B \ X := hAB
    calc A = A \ X ∪ X := (Finset.sdiff_union_of_subset hA').symm
      _ = B \ X ∪ X := by rw [hAB']
      _ = B := Finset.sdiff_union_of_subset hB'
  obtain ⟨L, hL⟩ : ∃ L : Finset (Finset ℕ), L = G.image (fun A => A \ X) := ⟨_, rfl⟩
  have hLcard : L.card = G.card := by
    rw [hL]
    exact Finset.card_image_of_injOn hinj
  have memL : ∀ B, B ∈ L ↔ ∃ A ∈ G, A \ X = B := by
    intro B
    rw [hL, Finset.mem_image]
  have hLk : ∀ B ∈ L, B.card = j := by
    intro B hB
    obtain ⟨A, hA, rfl⟩ := (memL B).1 hB
    obtain ⟨hAF, hXA⟩ := (memG A).1 hA
    have h1 := Finset.card_sdiff_add_card_eq_card hXA
    have h2 := hFk A hAF
    omega
  obtain ⟨S, hSL, hSr, hSun⟩ := hC j L hLk (by rw [hLcard]; exact hlt)
  unfold IsSunflowerFamily at hSun
  obtain ⟨Y, hY⟩ := hSun
  have hdisj : ∀ B ∈ L, Disjoint B X := by
    intro B hB
    obtain ⟨A, _, rfl⟩ := (memL B).1 hB
    exact Finset.sdiff_disjoint
  have hcancel : ∀ B : Finset ℕ, Disjoint B X → (B ∪ X) \ X = B := by
    intro B hd
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact h1
      · exact absurd h1 h2
    · intro h
      exact ⟨Or.inl h, Finset.disjoint_left.mp hd h⟩
  have hinj2 : Set.InjOn (fun B : Finset ℕ => B ∪ X) (S : Set (Finset ℕ)) := by
    intro B hB B' hB' h
    have h' : B ∪ X = B' ∪ X := h
    calc B = (B ∪ X) \ X := (hcancel B (hdisj B (hSL hB))).symm
      _ = (B' ∪ X) \ X := by rw [h']
      _ = B' := hcancel B' (hdisj B' (hSL hB'))
  have hsub : S.image (fun B => B ∪ X) ⊆ F := by
    intro A hA
    rw [Finset.mem_image] at hA
    obtain ⟨B, hB, rfl⟩ := hA
    obtain ⟨A0, hA0, rfl⟩ := (memL B).1 (hSL hB)
    obtain ⟨hA0F, hXA0⟩ := (memG A0).1 hA0
    show A0 \ X ∪ X ∈ F
    rw [Finset.sdiff_union_of_subset hXA0]
    exact hA0F
  have hcard : (S.image (fun B => B ∪ X)).card = r := by
    rw [Finset.card_image_of_injOn hinj2, hSr]
  have hsun : IsSunflowerFamily (S.image (fun B => B ∪ X)) := by
    unfold IsSunflowerFamily
    refine ⟨Y ∪ X, ?_⟩
    intro A hA B hB hAB
    rw [Finset.mem_image] at hA hB
    obtain ⟨A0, hA0, rfl⟩ := hA
    obtain ⟨B0, hB0, rfl⟩ := hB
    have hne : A0 ≠ B0 := by
      intro h
      exact hAB (by rw [h])
    rw [← hY A0 hA0 B0 hB0 hne]
    ext x
    simp only [Finset.mem_union, Finset.mem_inter]
    tauto
  exact hfree _ hsub hcard hsun

theorem layer_bound (r C : ℕ)
    (hC : ∀ k : ℕ, ∀ F : Finset (Finset ℕ),
      (∀ A ∈ F, A.card = k) → C ^ k < F.card →
        ∃ S : Finset (Finset ℕ), S ⊆ F ∧ S.card = r ∧ IsSunflowerFamily S)
    (n k j : ℕ) (F : Finset (Finset ℕ))
    (hF : ∀ A ∈ F, A ⊆ Finset.range n ∧ A.card = k)
    (hfree : ∀ S ⊆ F, S.card = r → ¬ IsSunflowerFamily S)
    (hjk : j ≤ k) :
    F.card * k.choose (k - j) ≤ n.choose (k - j) * C ^ j := by
  have h1 : ∀ A ∈ F,
      ((Finset.powersetCard (k - j) (Finset.range n)).filter (fun X => X ⊆ A)).card
        = k.choose (k - j) := by
    intro A hA
    have heq : (Finset.powersetCard (k - j) (Finset.range n)).filter (fun X => X ⊆ A)
        = Finset.powersetCard (k - j) A := by
      ext X
      simp only [Finset.mem_filter, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨_, h2⟩, h3⟩
        exact ⟨h3, h2⟩
      · rintro ⟨h3, h2⟩
        exact ⟨⟨h3.trans (hF A hA).1, h2⟩, h3⟩
    rw [heq, Finset.card_powersetCard, (hF A hA).2]
  have h2 : ∀ X ∈ Finset.powersetCard (k - j) (Finset.range n),
      (F.filter (fun A => X ⊆ A)).card ≤ C ^ j := by
    intro X hX
    rw [Finset.mem_powersetCard] at hX
    exact link_bound r C hC F k j (fun A hA => (hF A hA).2) hfree X hX.2 hjk
  calc F.card * k.choose (k - j) = ∑ A ∈ F, k.choose (k - j) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ = ∑ A ∈ F,
          ((Finset.powersetCard (k - j) (Finset.range n)).filter (fun X => X ⊆ A)).card :=
        Finset.sum_congr rfl (fun A hA => (h1 A hA).symm)
    _ = ∑ A ∈ F, ∑ X ∈ Finset.powersetCard (k - j) (Finset.range n),
          (if X ⊆ A then (1 : ℕ) else 0) := by
        simp only [Finset.card_filter]
    _ = ∑ X ∈ Finset.powersetCard (k - j) (Finset.range n), ∑ A ∈ F,
          (if X ⊆ A then (1 : ℕ) else 0) := Finset.sum_comm
    _ = ∑ X ∈ Finset.powersetCard (k - j) (Finset.range n),
          (F.filter (fun A => X ⊆ A)).card := by
        simp only [Finset.card_filter]
    _ ≤ ∑ X ∈ Finset.powersetCard (k - j) (Finset.range n), C ^ j :=
        Finset.sum_le_sum h2
    _ = n.choose (k - j) * C ^ j := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, Finset.card_range]

theorem pow_le_choose_of (a N j : ℕ) (h : a * j + j ≤ N) : a ^ j ≤ N.choose j := by
  have key : ∀ i, i ≤ j → a ^ i ≤ N.choose i := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have ih' := ih (by omega)
      have hstep := Nat.choose_succ_right_eq N i
      have hmul : a * (i + 1) ≤ a * j := mul_le_mul_of_nonneg_left hi (Nat.zero_le a)
      have hNi : a * (i + 1) ≤ N - i := by omega
      have hle : a ^ (i + 1) * (i + 1) ≤ N.choose (i + 1) * (i + 1) := by
        rw [hstep, pow_succ, mul_assoc]
        exact Nat.mul_le_mul ih' hNi
      exact Nat.le_of_mul_le_mul_right hle (Nat.succ_pos i)
  exact key j le_rfl

theorem main : Hypothesis → Result := by
  intro hH r
  obtain ⟨C, hC⟩ := hH r
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = 2 * (C + 1) := ⟨_, rfl⟩
  refine ⟨M, ?_⟩
  intro n k j F hF hfree hjk hn
  have hlay := layer_bound r C hC n k j F hF hfree hjk
  have hkn : k ≤ n := by omega
  have hpos : 0 < k.choose (k - j) := Nat.choose_pos (Nat.sub_le k j)
  have hcm : n.choose k * k.choose (k - j)
      = n.choose (k - j) * (n - (k - j)).choose (k - (k - j)) := by
    first
      | exact Nat.choose_mul hkn (Nat.sub_le k j)
      | exact Nat.choose_mul (Nat.sub_le k j)
      | exact Nat.choose_mul (n := n) (Nat.sub_le k j)
  have hkk : k - (k - j) = j := by omega
  rw [hkk] at hcm
  have hpow : M ^ j ≤ (n - (k - j)).choose j := by
    apply pow_le_choose_of
    omega
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc F.card * 2 ^ j * k.choose (k - j) = F.card * k.choose (k - j) * 2 ^ j := by ring
    _ ≤ n.choose (k - j) * C ^ j * 2 ^ j :=
        mul_le_mul_of_nonneg_right hlay (Nat.zero_le _)
    _ ≤ n.choose (k - j) * (C + 1) ^ j * 2 ^ j := by
        gcongr <;> omega
    _ = n.choose (k - j) * M ^ j := by
        rw [hM, mul_pow]
        ring
    _ ≤ n.choose (k - j) * (n - (k - j)).choose j :=
        mul_le_mul_of_nonneg_left hpow (Nat.zero_le _)
    _ = n.choose k * k.choose (k - j) := hcm.symm
