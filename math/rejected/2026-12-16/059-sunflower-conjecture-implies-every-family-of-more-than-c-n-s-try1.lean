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
/-- For each `r` there is `c < 2` such that, for all large `n`, every family of
more than `c ^ n` subsets of `{0, ..., n-1}` (of arbitrary sizes) contains
`r` distinct sets forming a sunflower. -/
def Result : Prop :=
  ∀ r : ℕ, ∃ c : ℝ, 1 < c ∧ c < 2 ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ F : Finset (Finset ℕ), (∀ A ∈ F, A ⊆ Finset.range n) →
      c ^ n < (F.card : ℝ) →
        ∃ S : Finset (Finset ℕ), S ⊆ F ∧ S.card = r ∧ IsSunflowerFamily S

-- @@ Proof
lemma choose_lower (a : ℕ) (ha : 1 ≤ a) (k : ℕ) : a ^ k ≤ (a * k).choose k := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have e : (b + 1) * (k + 1) = ((b + 1) * k + b) + 1 := by ring
    have h1 : (((b + 1) * k + b) + 1) * ((b + 1) * k + b).choose k
        = (((b + 1) * k + b) + 1).choose (k + 1) * (k + 1) := by
      first
        | exact Nat.add_one_mul_choose_eq _ _
        | exact Nat.succ_mul_choose_eq _ _
    rw [← e] at h1
    have h2 : ((b + 1) * k).choose k ≤ ((b + 1) * k + b).choose k :=
      Nat.choose_le_choose k (Nat.le_add_right _ _)
    have h3 : (b + 1) * ((b + 1) * k + b).choose k
        = ((b + 1) * (k + 1)).choose (k + 1) := by
      have h4 : (b + 1) * ((b + 1) * k + b).choose k * (k + 1)
          = ((b + 1) * (k + 1)).choose (k + 1) * (k + 1) := by
        calc (b + 1) * ((b + 1) * k + b).choose k * (k + 1)
            = ((b + 1) * (k + 1)) * ((b + 1) * k + b).choose k :=
              mul_right_comm _ _ _
          _ = ((b + 1) * (k + 1)).choose (k + 1) * (k + 1) := h1
      exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k) h4
    calc (b + 1) ^ (k + 1) = (b + 1) * (b + 1) ^ k := by ring
      _ ≤ (b + 1) * ((b + 1) * k).choose k := Nat.mul_le_mul_left _ ih
      _ ≤ (b + 1) * ((b + 1) * k + b).choose k := Nat.mul_le_mul_left _ h2
      _ = ((b + 1) * (k + 1)).choose (k + 1) := h3

lemma small_count (n m : ℕ) (F : Finset (Finset ℕ))
    (hF : ∀ A ∈ F, A ⊆ Finset.range n) (hs : ∀ A ∈ F, A.card ≤ m) :
    F.card * 2 ^ (n - m) ≤ 3 ^ n := by
  have h := Finset.sum_pow_mul_eq_add_pow (1 : ℕ) 2 (Finset.range n)
  simp only [Finset.card_range, one_pow, one_mul] at h
  calc F.card * 2 ^ (n - m) = ∑ _A ∈ F, 2 ^ (n - m) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ A ∈ F, 2 ^ (n - A.card) :=
        Finset.sum_le_sum fun A hA =>
          Nat.pow_le_pow_right (by norm_num) (Nat.sub_le_sub_left (hs A hA) n)
    _ ≤ ∑ A ∈ (Finset.range n).powerset, 2 ^ (n - A.card) :=
        Finset.sum_le_sum_of_subset
          (fun A hA => Finset.mem_powerset.2 (hF A hA))
    _ = 3 ^ n := by
        first
          | exact h
          | simpa using h

lemma sdiff_twice {A U : Finset ℕ} (hUA : U ⊆ A) : A \ (A \ U) = U := by
  ext x
  simp only [Finset.mem_sdiff]
  constructor
  · rintro ⟨h1, h2⟩
    by_contra h
    exact h2 ⟨h1, h⟩
  · intro h
    exact ⟨hUA h, fun h' => h'.2 h⟩

lemma large_count (n k m B : ℕ) (F : Finset (Finset ℕ))
    (hF : ∀ A ∈ F, A ⊆ Finset.range n) (hl : ∀ A ∈ F, m ≤ A.card)
    (hB : ∀ T : Finset ℕ, T ⊆ Finset.range n →
      (F.filter (fun A => T ⊆ A ∧ (A \ T).card = k)).card ≤ B) :
    F.card * m.choose k ≤ 2 ^ n * B := by
  have h1 : ∀ A ∈ F, m.choose k ≤
      ((Finset.range n).powerset.filter
        (fun T => T ⊆ A ∧ (A \ T).card = k)).card := by
    intro A hA
    have hsub : (Finset.powersetCard k A).image (fun U => A \ U) ⊆
        (Finset.range n).powerset.filter
          (fun T => T ⊆ A ∧ (A \ T).card = k) := by
      intro T hT
      obtain ⟨U, hU, hUT⟩ := Finset.mem_image.1 hT
      have e : A \ U = T := hUT
      obtain ⟨hUA, hUk⟩ := Finset.mem_powersetCard.1 hU
      have hTA : T ⊆ A := by
        rw [← e]
        exact Finset.sdiff_subset
      have hc : (A \ T).card = k := by
        rw [← e, sdiff_twice hUA]
        exact hUk
      exact Finset.mem_filter.2
        ⟨Finset.mem_powerset.2 (hTA.trans (hF A hA)), hTA, hc⟩
    have hinj : Set.InjOn (fun U => A \ U)
        (↑(Finset.powersetCard k A) : Set (Finset ℕ)) := by
      intro U hU V hV h
      have hU' := (Finset.mem_powersetCard.1 (Finset.mem_coe.1 hU)).1
      have hV' := (Finset.mem_powersetCard.1 (Finset.mem_coe.1 hV)).1
      have h' : A \ U = A \ V := h
      calc U = A \ (A \ U) := (sdiff_twice hU').symm
        _ = A \ (A \ V) := by rw [h']
        _ = V := sdiff_twice hV'
    calc m.choose k ≤ A.card.choose k := Nat.choose_le_choose k (hl A hA)
      _ = ((Finset.powersetCard k A).image (fun U => A \ U)).card := by
          rw [Finset.card_image_of_injOn hinj, Finset.card_powersetCard]
      _ ≤ _ := Finset.card_le_card hsub
  calc F.card * m.choose k = ∑ _A ∈ F, m.choose k := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ A ∈ F, ((Finset.range n).powerset.filter
          (fun T => T ⊆ A ∧ (A \ T).card = k)).card :=
        Finset.sum_le_sum fun A hA => h1 A hA
    _ = ∑ T ∈ (Finset.range n).powerset,
          (F.filter (fun A => T ⊆ A ∧ (A \ T).card = k)).card := by
        simp only [Finset.card_filter]
        exact Finset.sum_comm
    _ ≤ ∑ _T ∈ (Finset.range n).powerset, B :=
        Finset.sum_le_sum fun T hT => hB T (Finset.mem_powerset.1 hT)
    _ = 2 ^ n * B := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_powerset,
          Finset.card_range]

lemma lift_sunflower (r C : ℕ)
    (hC : ∀ k : ℕ, ∀ F : Finset (Finset ℕ),
      (∀ A ∈ F, A.card = k) → C ^ k < F.card →
        ∃ S : Finset (Finset ℕ), S ⊆ F ∧ S.card = r ∧ IsSunflowerFamily S)
    (k : ℕ) (T : Finset ℕ) (F : Finset (Finset ℕ))
    (h : C ^ k < (F.filter (fun A => T ⊆ A ∧ (A \ T).card = k)).card) :
    ∃ S : Finset (Finset ℕ), S ⊆ F ∧ S.card = r ∧ IsSunflowerFamily S := by
  obtain ⟨G, hG⟩ : ∃ G, G = F.filter (fun A => T ⊆ A ∧ (A \ T).card = k) :=
    ⟨_, rfl⟩
  rw [← hG] at h
  have hmem : ∀ A ∈ G, A ∈ F ∧ T ⊆ A ∧ (A \ T).card = k := by
    intro A hA
    rw [hG] at hA
    exact Finset.mem_filter.1 hA
  have back : ∀ A ∈ G, (A \ T) ∪ T = A := fun A hA =>
    Finset.sdiff_union_of_subset (hmem A hA).2.1
  have hinj : Set.InjOn (fun A => A \ T) (↑G : Set (Finset ℕ)) := by
    intro A hA B hB hAB
    have h' : A \ T = B \ T := hAB
    calc A = (A \ T) ∪ T := (back A (Finset.mem_coe.1 hA)).symm
      _ = (B \ T) ∪ T := by rw [h']
      _ = B := back B (Finset.mem_coe.1 hB)
  have hcard : (G.image (fun A => A \ T)).card = G.card :=
    Finset.card_image_of_injOn hinj
  have hunif : ∀ U ∈ G.image (fun A => A \ T), U.card = k := by
    intro U hU
    obtain ⟨A, hA, hAU⟩ := Finset.mem_image.1 hU
    have e : A \ T = U := hAU
    rw [← e]
    exact (hmem A hA).2.2
  obtain ⟨S', hS', hr, hsun⟩ :=
    hC k (G.image (fun A => A \ T)) hunif (by rw [hcard]; exact h)
  obtain ⟨Y, hY⟩ := hsun
  have hform : ∀ U ∈ S', U ∪ T ∈ F ∧ (U ∪ T) \ T = U := by
    intro U hU
    obtain ⟨A, hA, hAU⟩ := Finset.mem_image.1 (hS' hU)
    have e : A \ T = U := hAU
    have e2 : U ∪ T = A := by
      rw [← e]
      exact back A hA
    constructor
    · rw [e2]
      exact (hmem A hA).1
    · rw [e2]
      exact e
  have hinj2 : Set.InjOn (fun U => U ∪ T) (↑S' : Set (Finset ℕ)) := by
    intro U hU V hV hUV
    have h' : U ∪ T = V ∪ T := hUV
    calc U = (U ∪ T) \ T := (hform U (Finset.mem_coe.1 hU)).2.symm
      _ = (V ∪ T) \ T := by rw [h']
      _ = V := (hform V (Finset.mem_coe.1 hV)).2
  refine ⟨S'.image (fun U => U ∪ T), ?_, ?_, Y ∪ T, ?_⟩
  · intro A hA
    obtain ⟨U, hU, hUA⟩ := Finset.mem_image.1 hA
    have e : U ∪ T = A := hUA
    rw [← e]
    exact (hform U hU).1
  · rw [Finset.card_image_of_injOn hinj2]
    exact hr
  · intro A hA B hB hne
    obtain ⟨U, hU, hUA⟩ := Finset.mem_image.1 hA
    obtain ⟨V, hV, hVB⟩ := Finset.mem_image.1 hB
    have eA : U ∪ T = A := hUA
    have eB : V ∪ T = B := hVB
    have hUV : U ≠ V := by
      intro huv
      apply hne
      rw [← eA, ← eB, huv]
    have hk := hY U hU V hV hUV
    rw [← eA, ← eB, ← hk]
    ext x
    simp only [Finset.mem_inter, Finset.mem_union]
    tauto

lemma pow_aux (n j : ℕ) (h : 4 * j ≤ n) : 3 ^ n * 2 ^ j ≤ 4 ^ n := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
  have h162 : (162 : ℕ) = 3 ^ 4 * 2 := by norm_num
  have h256 : (256 : ℕ) = 4 ^ 4 := by norm_num
  calc 3 ^ (4 * j + i) * 2 ^ j = 162 ^ j * 3 ^ i := by
        rw [h162, mul_pow ((3 : ℕ) ^ 4) 2 j, pow_add (3 : ℕ) (4 * j) i,
          pow_mul (3 : ℕ) 4 j]
        ring
    _ ≤ 256 ^ j * 4 ^ i :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (by norm_num) j)
          (Nat.pow_le_pow_left (by norm_num) i)
    _ = 4 ^ (4 * j + i) := by
        rw [h256, pow_add (4 : ℕ) (4 * j) i, pow_mul (4 : ℕ) 4 j]

lemma small_final (n m k s : ℕ) (hmn : 4 * (m + k) ≤ n)
    (h : s * 2 ^ (n - m) ≤ 3 ^ n) : s * 2 ^ k ≤ 2 ^ n := by
  have hle : m ≤ n := by omega
  have e : (2 : ℕ) ^ n = 2 ^ (n - m) * 2 ^ m := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  have e4 : (4 : ℕ) ^ n = 2 ^ n * 2 ^ n := by
    have h4 : (4 : ℕ) = 2 * 2 := by norm_num
    rw [h4, mul_pow]
  have hfin : s * 2 ^ k * 2 ^ n ≤ 2 ^ n * 2 ^ n := by
    calc s * 2 ^ k * 2 ^ n = s * 2 ^ k * (2 ^ (n - m) * 2 ^ m) :=
          congrArg (fun z => s * 2 ^ k * z) e
      _ = s * 2 ^ (n - m) * 2 ^ (m + k) := by
          rw [pow_add (2 : ℕ) m k]
          ring
      _ ≤ 3 ^ n * 2 ^ (m + k) := Nat.mul_le_mul_right _ h
      _ ≤ 4 ^ n := pow_aux n (m + k) hmn
      _ = 2 ^ n * 2 ^ n := e4
  exact Nat.le_of_mul_le_mul_right hfin (pow_pos (by norm_num) n)

lemma free_bound (r C D : ℕ) (hCD : C ≤ D) (hD : 1 ≤ D)
    (hC : ∀ k : ℕ, ∀ F : Finset (Finset ℕ),
      (∀ A ∈ F, A.card = k) → C ^ k < F.card →
        ∃ S : Finset (Finset ℕ), S ⊆ F ∧ S.card = r ∧ IsSunflowerFamily S)
    (n k : ℕ) (hn : 12 * (D * k) ≤ n) (F : Finset (Finset ℕ))
    (hF : ∀ A ∈ F, A ⊆ Finset.range n)
    (hfree : ¬ ∃ S : Finset (Finset ℕ),
      S ⊆ F ∧ S.card = r ∧ IsSunflowerFamily S) :
    F.card * 2 ^ k ≤ 2 * 2 ^ n := by
  have hdk : k ≤ D * k := by
    calc k = 1 * k := (one_mul k).symm
      _ ≤ D * k := Nat.mul_le_mul_right k hD
  obtain ⟨m, hm⟩ : ∃ m, m = 2 * D * k := ⟨_, rfl⟩
  have hm' : m = 2 * (D * k) := by rw [hm, mul_assoc]
  have hmk : 4 * (m + k) ≤ n := by omega
  have hch : (2 * D) ^ k ≤ m.choose k := by
    rw [hm]
    exact choose_lower (2 * D) (by omega) k
  obtain ⟨Fs, hFs⟩ : ∃ Fs, Fs = F.filter (fun A => A.card ≤ m) := ⟨_, rfl⟩
  obtain ⟨Fl, hFl⟩ : ∃ Fl, Fl = F.filter (fun A => ¬ A.card ≤ m) := ⟨_, rfl⟩
  have memS : ∀ A ∈ Fs, A ∈ F ∧ A.card ≤ m := by
    intro A hA
    rw [hFs] at hA
    exact Finset.mem_filter.1 hA
  have memL : ∀ A ∈ Fl, A ∈ F ∧ ¬ A.card ≤ m := by
    intro A hA
    rw [hFl] at hA
    exact Finset.mem_filter.1 hA
  have hsplit : F.card ≤ Fs.card + Fl.card := by
    have hsub : F ⊆ Fs ∪ Fl := by
      intro A hA
      by_cases hc : A.card ≤ m
      · apply Finset.mem_union_left
        rw [hFs]
        exact Finset.mem_filter.2 ⟨hA, hc⟩
      · apply Finset.mem_union_right
        rw [hFl]
        exact Finset.mem_filter.2 ⟨hA, hc⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le Fs Fl)
  have hs : Fs.card * 2 ^ k ≤ 2 ^ n :=
    small_final n m k Fs.card hmk
      (small_count n m Fs (fun A hA => hF A (memS A hA).1)
        (fun A hA => (memS A hA).2))
  have hl : Fl.card * m.choose k ≤ 2 ^ n * D ^ k := by
    apply large_count n k m (D ^ k) Fl (fun A hA => hF A (memL A hA).1)
      (fun A hA => (not_le.1 (memL A hA).2).le)
    intro T _
    by_contra hcon
    have hlt := not_le.1 hcon
    obtain ⟨S, hS, hSr, hSun⟩ := lift_sunflower r C hC k T Fl
      (lt_of_le_of_lt (Nat.pow_le_pow_left hCD k) hlt)
    exact hfree ⟨S, fun A hA => (memL A (hS hA)).1, hSr, hSun⟩
  have hl' : Fl.card * 2 ^ k ≤ 2 ^ n := by
    have h1 : Fl.card * 2 ^ k * D ^ k ≤ 2 ^ n * D ^ k := by
      calc Fl.card * 2 ^ k * D ^ k = Fl.card * (2 * D) ^ k := by
            rw [mul_pow, mul_assoc]
        _ ≤ Fl.card * m.choose k := Nat.mul_le_mul_left _ hch
        _ ≤ 2 ^ n * D ^ k := hl
    exact Nat.le_of_mul_le_mul_right h1 (pow_pos hD k)
  calc F.card * 2 ^ k ≤ (Fs.card + Fl.card) * 2 ^ k :=
        Nat.mul_le_mul_right _ hsplit
    _ = Fs.card * 2 ^ k + Fl.card * 2 ^ k := add_mul _ _ _
    _ ≤ 2 ^ n + 2 ^ n := Nat.add_le_add hs hl'
    _ = 2 * 2 ^ n := (two_mul _).symm

lemma real_aux (M n q : ℕ) (x : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1 / 2)
    (hxM : (M : ℝ) * x = 1 / 2) (hn : n ≤ M * (q + 1)) :
    2 * (2 : ℝ) ^ n ≤ (2 * (1 - x)) ^ n * 2 ^ (q + 2) := by
  have h0 : (0 : ℝ) ≤ 1 - x := by linarith
  have h1 : 1 - x ≤ (1 : ℝ) := by linarith
  have hb : (1 / 2 : ℝ) ≤ (1 - x) ^ M := by
    have hbern := one_add_mul_le_pow (a := -x) (by linarith) M
    have e1 : (1 : ℝ) + -x = 1 - x := by ring
    have e2 : (M : ℝ) * -x = -(1 / 2) := by rw [mul_neg, hxM]
    rw [e1, e2] at hbern
    linarith
  have ht : (1 / 2 : ℝ) ^ (q + 1) ≤ (1 - x) ^ n := by
    calc (1 / 2 : ℝ) ^ (q + 1) ≤ ((1 - x) ^ M) ^ (q + 1) :=
          pow_le_pow_left₀ (by norm_num) hb _
      _ = (1 - x) ^ (M * (q + 1)) := (pow_mul (1 - x) M (q + 1)).symm
      _ ≤ (1 - x) ^ n := pow_le_pow_of_le_one h0 h1 hn
  have h2 : (1 / 2 : ℝ) ^ (q + 1) * 2 ^ (q + 2) = 2 := by
    have e1 : (2 : ℝ) ^ (q + 2) = 2 ^ (q + 1) * 2 := by ring
    have e2 : (1 / 2 : ℝ) * 2 = 1 := by norm_num
    rw [e1, ← mul_assoc, ← mul_pow, e2, one_pow, one_mul]
  calc 2 * (2 : ℝ) ^ n
      = 2 ^ n * ((1 / 2 : ℝ) ^ (q + 1) * 2 ^ (q + 2)) := by
        rw [h2, mul_comm]
    _ ≤ 2 ^ n * ((1 - x) ^ n * 2 ^ (q + 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right ht (by positivity)) (by positivity)
    _ = (2 * (1 - x)) ^ n * 2 ^ (q + 2) := by
        rw [mul_pow, mul_assoc]

theorem main : Hypothesis → Result := by
  intro h r
  obtain ⟨C, hC⟩ := h r
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = 24 * (C + 1) := ⟨_, rfl⟩
  have hMpos : 0 < M := by omega
  have hM24n : 24 ≤ M := by omega
  have hMr : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 hMpos
  have hM24 : (24 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM24n
  have hMne : (M : ℝ) ≠ 0 := ne_of_gt hMr
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (M : ℝ)⁻¹ / 2 := ⟨_, rfl⟩
  have hx0 : 0 < x := by
    rw [hx]
    exact div_pos (inv_pos.2 hMr) two_pos
  have hxM : (M : ℝ) * x = 1 / 2 := by
    rw [hx, ← mul_div_assoc, mul_inv_cancel₀ hMne]
  have h24 : 24 * x ≤ (M : ℝ) * x :=
    mul_le_mul_of_nonneg_right hM24 hx0.le
  have hx1 : x < 1 / 2 := by linarith
  refine ⟨2 * (1 - x), by linarith, by linarith, 2 * M, ?_⟩
  intro n hn F hF hcard
  by_contra hfree
  obtain ⟨q, hq⟩ : ∃ q, q = n / M := ⟨_, rfl⟩
  have hq1 : M * q ≤ n := by
    rw [hq]
    exact Nat.mul_div_le n M
  have hq2 : n ≤ M * (q + 1) := by
    rw [hq]
    exact (Nat.lt_mul_div_succ n hMpos).le
  have hq3 : 2 ≤ q := by
    rw [hq]
    exact (Nat.le_div_iff_mul_le hMpos).2 hn
  have hk : 12 * ((C + 1) * (q + 2)) ≤ n := by
    calc 12 * ((C + 1) * (q + 2)) ≤ 12 * ((C + 1) * (2 * q)) :=
          Nat.mul_le_mul_left 12 (Nat.mul_le_mul_left (C + 1) (by omega))
      _ = M * q := by
          rw [hM]
          ring
      _ ≤ n := hq1
  have hb := free_bound r C (C + 1) (Nat.le_succ C) (Nat.succ_pos C) hC
    n (q + 2) hk F hF hfree
  have hbR : (F.card : ℝ) * 2 ^ (q + 2) ≤ 2 * 2 ^ n := by exact_mod_cast hb
  have hreal := real_aux M n q x hx0 hx1.le hxM hq2
  have hlt : (2 * (1 - x)) ^ n * 2 ^ (q + 2)
      < (F.card : ℝ) * 2 ^ (q + 2) :=
    mul_lt_mul_of_pos_right hcard (by positivity)
  linarith
