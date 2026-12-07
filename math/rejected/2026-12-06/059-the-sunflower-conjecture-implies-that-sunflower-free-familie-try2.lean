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
/-- `F` contains `r` distinct members forming a sunflower. -/
def HasSunflower (r : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  ∃ S : Finset (Finset ℕ), S ⊆ F ∧ S.card = r ∧ IsSunflowerFamily S

/-- For every `r` there is `c > 0` such that every family of subsets of
`{0, ..., n-1}` without an `r`-petal sunflower has at most
`(n+1) * 2^(n - n/c)` members. -/
def Result : Prop :=
  ∀ r : ℕ, ∃ c : ℕ, 0 < c ∧ ∀ n : ℕ, ∀ F : Finset (Finset ℕ),
    (∀ A ∈ F, A ⊆ Finset.range n) → ¬ HasSunflower r F →
      F.card ≤ (n + 1) * 2 ^ (n - n / c)

-- @@ Proof
theorem sf_le_two_pow (C : ℕ) : C ≤ 2 ^ C := by
  induction C with
  | zero => simp
  | succ n ih =>
    have hpos : 0 < 2 ^ n := by positivity
    rw [pow_succ]
    omega

theorem sf_level (hH : Hypothesis) (r : ℕ) : ∃ L : ℕ, ∀ k : ℕ, ∀ G : Finset (Finset ℕ),
    (∀ A ∈ G, A.card = k) → ¬ HasSunflower r G → G.card ≤ 2 ^ (L * k) := by
  unfold Hypothesis at hH
  obtain ⟨C, hC⟩ := hH r
  refine ⟨C, fun k G hk hG => ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  have h1 : C ^ k ≤ 2 ^ (C * k) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (sf_le_two_pow C) k
  obtain ⟨S, hS, hcard, hsun⟩ := hC k G hk (lt_of_le_of_lt h1 hlt)
  apply hG
  unfold HasSunflower
  exact ⟨S, hS, hcard, hsun⟩

theorem sf_mem_link {G : Finset (Finset ℕ)} {X B : Finset ℕ}
    (hB : B ∈ (G.filter (fun A => X ⊆ A)).image (fun A => A \ X)) :
    B ∪ X ∈ G ∧ ∀ x ∈ B, x ∉ X := by
  simp only [Finset.mem_image, Finset.mem_filter] at hB
  obtain ⟨A, ⟨hAG, hXA⟩, rfl⟩ := hB
  refine ⟨?_, fun x hx => (Finset.mem_sdiff.1 hx).2⟩
  rw [Finset.sdiff_union_of_subset hXA]
  exact hAG

theorem sf_union_inj {X B B' : Finset ℕ} (hB : ∀ x ∈ B, x ∉ X) (hB' : ∀ x ∈ B', x ∉ X)
    (h : B ∪ X = B' ∪ X) : B = B' := by
  ext x
  constructor
  · intro hx
    have hm : x ∈ B' ∪ X := by
      rw [← h]
      exact Finset.mem_union_left X hx
    rcases Finset.mem_union.1 hm with h1 | h1
    · exact h1
    · exact absurd h1 (hB x hx)
  · intro hx
    have hm : x ∈ B ∪ X := by
      rw [h]
      exact Finset.mem_union_left X hx
    rcases Finset.mem_union.1 hm with h1 | h1
    · exact h1
    · exact absurd h1 (hB' x hx)

theorem sf_link_noSun {r : ℕ} {G : Finset (Finset ℕ)} (hG : ¬ HasSunflower r G)
    (X : Finset ℕ) :
    ¬ HasSunflower r ((G.filter (fun A => X ⊆ A)).image (fun A => A \ X)) := by
  unfold HasSunflower at hG ⊢
  rintro ⟨S, hS, hcard, hsun⟩
  unfold IsSunflowerFamily at hsun
  obtain ⟨Y, hY⟩ := hsun
  apply hG
  refine ⟨S.image (fun B => B ∪ X), ?_, ?_, ?_⟩
  · intro A hA
    simp only [Finset.mem_image] at hA
    obtain ⟨B, hB, rfl⟩ := hA
    exact (sf_mem_link (hS hB)).1
  · rw [Finset.card_image_of_injOn]
    · exact hcard
    · intro B hB B' hB' h
      exact sf_union_inj (sf_mem_link (hS (Finset.mem_coe.1 hB))).2
        (sf_mem_link (hS (Finset.mem_coe.1 hB'))).2 h
  · unfold IsSunflowerFamily
    refine ⟨Y ∪ X, ?_⟩
    intro A₁ hA₁ A₂ hA₂ hne
    simp only [Finset.mem_image] at hA₁ hA₂
    obtain ⟨B, hB, rfl⟩ := hA₁
    obtain ⟨B', hB', rfl⟩ := hA₂
    have hne' : B ≠ B' := by
      rintro rfl
      exact hne rfl
    rw [← hY B hB B' hB' hne']
    ext x
    simp only [Finset.mem_inter, Finset.mem_union]
    tauto

theorem sf_link_card {G : Finset (Finset ℕ)} (X : Finset ℕ) :
    (G.filter (fun A => X ⊆ A)).card
      = ((G.filter (fun A => X ⊆ A)).image (fun A => A \ X)).card := by
  rw [Finset.card_image_of_injOn]
  intro A hA A' hA' h
  have hA1 : X ⊆ A := (Finset.mem_filter.1 (Finset.mem_coe.1 hA)).2
  have hA2 : X ⊆ A' := (Finset.mem_filter.1 (Finset.mem_coe.1 hA')).2
  have h' : A \ X = A' \ X := h
  calc A = A \ X ∪ X := (Finset.sdiff_union_of_subset hA1).symm
    _ = A' \ X ∪ X := by rw [h']
    _ = A' := Finset.sdiff_union_of_subset hA2

theorem sf_link_uniform {G : Finset (Finset ℕ)} {k : ℕ} (hcard : ∀ A ∈ G, A.card = k)
    (X : Finset ℕ) :
    ∀ B ∈ (G.filter (fun A => X ⊆ A)).image (fun A => A \ X), B.card = k - X.card := by
  intro B hB
  simp only [Finset.mem_image, Finset.mem_filter] at hB
  obtain ⟨A, ⟨hAG, hXA⟩, rfl⟩ := hB
  have h1 := Finset.card_sdiff_add_card_eq_card hXA
  have h2 := hcard A hAG
  omega

theorem sf_double_count (G : Finset (Finset ℕ)) (n k s : ℕ)
    (hsub : ∀ A ∈ G, A ⊆ Finset.range n) (hcard : ∀ A ∈ G, A.card = k) (M : ℕ)
    (hlink : ∀ X : Finset ℕ, X.card = s → (G.filter (fun A => X ⊆ A)).card ≤ M) :
    G.card * k.choose s ≤ n.choose s * M := by
  have left : ∀ A ∈ G,
      (((Finset.range n).powersetCard s).filter (fun X => X ⊆ A)).card = k.choose s := by
    intro A hA
    have h : ((Finset.range n).powersetCard s).filter (fun X => X ⊆ A)
        = A.powersetCard s := by
      ext X
      simp only [Finset.mem_filter, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨_, h2⟩, h3⟩
        exact ⟨h3, h2⟩
      · rintro ⟨h3, h2⟩
        exact ⟨⟨h3.trans (hsub A hA), h2⟩, h3⟩
    rw [h, Finset.card_powersetCard, hcard A hA]
  have key : ∑ A ∈ G, (((Finset.range n).powersetCard s).filter (fun X => X ⊆ A)).card
      = ∑ X ∈ (Finset.range n).powersetCard s, (G.filter (fun A => X ⊆ A)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  calc G.card * k.choose s = ∑ A ∈ G, k.choose s := by
        rw [Finset.sum_const, smul_eq_mul]
    _ = ∑ A ∈ G, (((Finset.range n).powersetCard s).filter (fun X => X ⊆ A)).card :=
        Finset.sum_congr rfl (fun A hA => (left A hA).symm)
    _ = ∑ X ∈ (Finset.range n).powersetCard s, (G.filter (fun A => X ⊆ A)).card := key
    _ ≤ ∑ X ∈ (Finset.range n).powersetCard s, M :=
        Finset.sum_le_sum (fun X hX => hlink X (Finset.mem_powersetCard.1 hX).2)
    _ = n.choose s * M := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_range, smul_eq_mul]

theorem sf_fact_le_pow (t : ℕ) : t.factorial ≤ t ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.factorial_succ, pow_succ']
    exact Nat.mul_le_mul_left _ (ih.trans (Nat.pow_le_pow_left (Nat.le_succ t) t))

theorem sf_pow_le_choose (m t k : ℕ) (h : m * t + t ≤ k) : m ^ t ≤ k.choose t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  have h1 : (m * t) ^ t ≤ (k + 1 - t) ^ t := Nat.pow_le_pow_left (by omega) t
  have h2 : (k + 1 - t) ^ t ≤ k.descFactorial t := Nat.pow_sub_le_descFactorial k t
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h2
  have h3 : t.factorial * k.choose t ≤ t ^ t * k.choose t :=
    Nat.mul_le_mul_right _ (sf_fact_le_pow t)
  have h4 : t ^ t * m ^ t ≤ t ^ t * k.choose t := by
    calc t ^ t * m ^ t = (m * t) ^ t := by rw [mul_pow, mul_comm]
      _ ≤ t ^ t * k.choose t := h1.trans (h2.trans h3)
  exact Nat.le_of_mul_le_mul_left h4 (by positivity)

theorem sf_choose_le_two_pow (n s : ℕ) : n.choose s ≤ 2 ^ n := by
  rcases Nat.lt_or_ge n s with h | h
  · rw [Nat.choose_eq_zero_of_lt h]
    exact Nat.zero_le _
  · rw [← Nat.sum_range_choose n]
    exact Finset.single_le_sum (f := fun i => n.choose i) (fun i _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega))

theorem sf_level_bound {r L : ℕ}
    (hL : ∀ k : ℕ, ∀ G : Finset (Finset ℕ), (∀ A ∈ G, A.card = k) →
      ¬ HasSunflower r G → G.card ≤ 2 ^ (L * k))
    (m c : ℕ) (hm : m = 2 ^ (L + 1)) (hc : c = L * (m + 1) + 1)
    (n k : ℕ) (G : Finset (Finset ℕ)) (hsub : ∀ A ∈ G, A ⊆ Finset.range n)
    (hcard : ∀ A ∈ G, A.card = k) (hG : ¬ HasSunflower r G) :
    G.card ≤ 2 ^ (n - n / c) := by
  have hjc : c * (n / c) ≤ n := Nat.mul_div_le n c
  have hjn : n / c ≤ n := Nat.div_le_self n c
  generalize hj : n / c = j at hjc hjn ⊢
  by_cases hsmall : L * k ≤ n - j
  · exact (hL k G hcard hG).trans (Nat.pow_le_pow_right (by norm_num) hsmall)
  rw [not_le] at hsmall
  have hjt : j ≤ k / (m + 1) := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    by_contra hcon
    rw [not_le] at hcon
    have e1 : L * k ≤ L * (j * (m + 1)) := Nat.mul_le_mul_left L hcon.le
    have e2 : c * j = L * (j * (m + 1)) + j := by rw [hc]; ring
    omega
  have htk : (m + 1) * (k / (m + 1)) ≤ k := Nat.mul_div_le k (m + 1)
  generalize ht : k / (m + 1) = t at hjt htk
  have htle : t ≤ k := by
    have : t ≤ (m + 1) * t := Nat.le_mul_of_pos_left t (by omega)
    omega
  have hlink : ∀ X : Finset ℕ, X.card = k - t →
      (G.filter (fun A => X ⊆ A)).card ≤ 2 ^ (L * t) := by
    intro X hX
    rw [sf_link_card X]
    have hu := sf_link_uniform hcard X
    rw [hX] at hu
    have hkt : k - (k - t) = t := by omega
    rw [hkt] at hu
    exact hL t _ hu (sf_link_noSun hG X)
  have hdc := sf_double_count G n k (k - t) hsub hcard (2 ^ (L * t)) hlink
  rw [Nat.choose_symm htle] at hdc
  have hch : m ^ t ≤ k.choose t := sf_pow_le_choose m t k (by
    have : (m + 1) * t = m * t + t := by ring
    omega)
  have hmt : m ^ t = 2 ^ t * 2 ^ (L * t) := by
    rw [hm, ← pow_mul, ← pow_add]
    congr 1
    ring
  have h2n := sf_choose_le_two_pow n (k - t)
  have hA : (G.card * 2 ^ t) * 2 ^ (L * t) ≤ 2 ^ n * 2 ^ (L * t) := by
    calc (G.card * 2 ^ t) * 2 ^ (L * t) = G.card * m ^ t := by rw [hmt, mul_assoc]
      _ ≤ G.card * k.choose t := Nat.mul_le_mul_left _ hch
      _ ≤ n.choose (k - t) * 2 ^ (L * t) := hdc
      _ ≤ 2 ^ n * 2 ^ (L * t) := Nat.mul_le_mul_right _ h2n
  have hB : G.card * 2 ^ t ≤ 2 ^ n := Nat.le_of_mul_le_mul_right hA (by positivity)
  have hC : G.card * 2 ^ j ≤ 2 ^ (n - j) * 2 ^ j := by
    calc G.card * 2 ^ j ≤ G.card * 2 ^ t :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hjt)
      _ ≤ 2 ^ n := hB
      _ = 2 ^ (n - j) * 2 ^ j := by rw [← pow_add, Nat.sub_add_cancel hjn]
  exact Nat.le_of_mul_le_mul_right hC (by positivity)

theorem main : Hypothesis → Result := by
  intro hH
  unfold Result
  intro r
  obtain ⟨L, hL⟩ := sf_level hH r
  refine ⟨L * (2 ^ (L + 1) + 1) + 1, by omega, ?_⟩
  intro n F hsub hF
  have hmaps : ∀ A ∈ F, A.card ∈ Finset.range (n + 1) := by
    intro A hA
    have h := Finset.card_le_card (hsub A hA)
    rw [Finset.card_range] at h
    exact Finset.mem_range.2 (by omega)
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  calc ∑ k ∈ Finset.range (n + 1), (F.filter (fun A => A.card = k)).card
      ≤ ∑ k ∈ Finset.range (n + 1), 2 ^ (n - n / (L * (2 ^ (L + 1) + 1) + 1)) := by
        apply Finset.sum_le_sum
        intro k _
        refine sf_level_bound hL (2 ^ (L + 1)) _ rfl rfl n k _ ?_ ?_ ?_
        · intro A hA
          exact hsub A (Finset.mem_filter.1 hA).1
        · intro A hA
          exact (Finset.mem_filter.1 hA).2
        · intro hS
          apply hF
          unfold HasSunflower at hS ⊢
          obtain ⟨S, hS1, hS2, hS3⟩ := hS
          exact ⟨S, hS1.trans (Finset.filter_subset _ _), hS2, hS3⟩
    _ = (n + 1) * 2 ^ (n - n / (L * (2 ^ (L + 1) + 1) + 1)) := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
