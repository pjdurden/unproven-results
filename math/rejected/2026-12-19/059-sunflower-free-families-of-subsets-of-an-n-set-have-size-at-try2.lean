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
/-- Erdős–Szemerédi-type bound: for every `r` there is `a > 0` such that any family
of subsets of `{0, …, n-1}` with no `r`-sunflower has size at most
`(n+1) * 2^n / 2^(n/a)`, i.e. exponentially fewer than `2^n` sets. -/
def Result : Prop :=
  ∀ r : ℕ, ∃ a : ℕ, 0 < a ∧ ∀ n : ℕ, ∀ F : Finset (Finset ℕ),
    (∀ A ∈ F, A ⊆ Finset.range n) →
    (∀ S : Finset (Finset ℕ), S ⊆ F → S.card = r → ¬ IsSunflowerFamily S) →
    2 ^ (n / a) * F.card ≤ (n + 1) * 2 ^ n

-- @@ Proof
theorem lt_two_pow' (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; omega

theorem choose_le_pow2 (n j : ℕ) : n.choose j ≤ 2 ^ n := by
  rcases Nat.lt_or_ge n j with h | h
  · rw [Nat.choose_eq_zero_of_lt h]; exact Nat.zero_le _
  · rw [← Nat.sum_range_choose n]
    exact Finset.single_le_sum (f := fun i => n.choose i) (fun i _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le h))

theorem choose_lower (b m : ℕ) (hbm : b + 1 ≤ m) :
    ∀ t k : ℕ, t * m ≤ k → b ^ t ≤ k.choose t := by
  intro t
  induction t with
  | zero => intro k _; simp
  | succ t ih =>
    intro k hk
    have hk' : t * m ≤ k := le_trans (Nat.mul_le_mul (Nat.le_succ t) (le_refl m)) hk
    have ih' := ih k hk'
    have h1 : (t + 1) * (b + 1) ≤ (t + 1) * m := Nat.mul_le_mul (le_refl (t + 1)) hbm
    have e : (t + 1) * (b + 1) = b * (t + 1) + t + 1 := by ring
    have h2 : b * (t + 1) ≤ k - t := by omega
    have h3 : b ^ (t + 1) * (t + 1) ≤ k.choose (t + 1) * (t + 1) := by
      calc b ^ (t + 1) * (t + 1) = b ^ t * (b * (t + 1)) := by ring
        _ ≤ k.choose t * (k - t) := Nat.mul_le_mul ih' h2
        _ = k.choose (t + 1) * (t + 1) := (Nat.choose_succ_right_eq k t).symm
    exact le_of_mul_le_mul_right h3 (Nat.succ_pos t)

theorem link_bound (r C t : ℕ)
    (hC : ∀ F : Finset (Finset ℕ), (∀ A ∈ F, A.card = t) → C ^ t < F.card →
      ∃ S : Finset (Finset ℕ), S ⊆ F ∧ S.card = r ∧ IsSunflowerFamily S)
    (F : Finset (Finset ℕ))
    (hfree : ∀ S : Finset (Finset ℕ), S ⊆ F → S.card = r → ¬ IsSunflowerFamily S)
    (X : Finset ℕ) (G : Finset (Finset ℕ)) (hGF : G ⊆ F)
    (hG : ∀ A ∈ G, X ⊆ A ∧ A.card = X.card + t) :
    G.card ≤ C ^ t := by
  by_contra hlt
  rw [not_le] at hlt
  have hinj : Set.InjOn (fun A : Finset ℕ => A \ X) (G : Set (Finset ℕ)) := by
    intro A hA A' hA' h
    have hA2 := (hG A (Finset.mem_coe.mp hA)).1
    have hA'2 := (hG A' (Finset.mem_coe.mp hA')).1
    have h' : A \ X = A' \ X := h
    calc A = A \ X ∪ X := (Finset.sdiff_union_of_subset hA2).symm
      _ = A' \ X ∪ X := by rw [h']
      _ = A' := Finset.sdiff_union_of_subset hA'2
  have hHcard : (G.image (fun A : Finset ℕ => A \ X)).card = G.card :=
    Finset.card_image_of_injOn hinj
  have hHt : ∀ B ∈ G.image (fun A : Finset ℕ => A \ X), B.card = t := by
    intro B hB
    simp only [Finset.mem_image] at hB
    obtain ⟨A, hA, rfl⟩ := hB
    have h1 := Finset.card_sdiff_add_card_eq_card (hG A hA).1
    have h2 := (hG A hA).2
    omega
  obtain ⟨S, hSH, hScard, Y, hY⟩ :=
    hC (G.image (fun A : Finset ℕ => A \ X)) hHt (by rw [hHcard]; exact hlt)
  have hunion : ∀ B ∈ S, B ∪ X ∈ G ∧ (B ∪ X) \ X = B := by
    intro B hB
    have hB' := hSH hB
    simp only [Finset.mem_image] at hB'
    obtain ⟨A, hA, hAB⟩ := hB'
    rw [← hAB, Finset.sdiff_union_of_subset (hG A hA).1]
    exact ⟨hA, rfl⟩
  have hinj2 : Set.InjOn (fun B : Finset ℕ => B ∪ X) (S : Set (Finset ℕ)) := by
    intro B hB B' hB' h
    have h' : B ∪ X = B' ∪ X := h
    calc B = (B ∪ X) \ X := ((hunion B (Finset.mem_coe.mp hB)).2).symm
      _ = (B' ∪ X) \ X := by rw [h']
      _ = B' := (hunion B' (Finset.mem_coe.mp hB')).2
  have hsub : S.image (fun B : Finset ℕ => B ∪ X) ⊆ F := by
    intro A hA
    simp only [Finset.mem_image] at hA
    obtain ⟨B, hB, rfl⟩ := hA
    exact hGF (hunion B hB).1
  have hcard : (S.image (fun B : Finset ℕ => B ∪ X)).card = r := by
    rw [Finset.card_image_of_injOn hinj2, hScard]
  have hsf : IsSunflowerFamily (S.image (fun B : Finset ℕ => B ∪ X)) := by
    refine ⟨Y ∪ X, ?_⟩
    intro A hA A' hA' hne
    simp only [Finset.mem_image] at hA hA'
    obtain ⟨B, hB, rfl⟩ := hA
    obtain ⟨B', hB', rfl⟩ := hA'
    have hBne : B ≠ B' := by
      intro hBB
      exact hne (by rw [hBB])
    rw [← hY B hB B' hB' hBne]
    ext x
    simp only [Finset.mem_inter, Finset.mem_union]
    tauto
  exact hfree _ hsub hcard hsf

theorem layer_count (r D n k t : ℕ) (htk : t ≤ k)
    (hD : ∀ F : Finset (Finset ℕ), (∀ A ∈ F, A.card = t) → D ^ t < F.card →
      ∃ S : Finset (Finset ℕ), S ⊆ F ∧ S.card = r ∧ IsSunflowerFamily S)
    (F : Finset (Finset ℕ))
    (hfree : ∀ S : Finset (Finset ℕ), S ⊆ F → S.card = r → ¬ IsSunflowerFamily S)
    (G : Finset (Finset ℕ)) (hGF : G ⊆ F)
    (hG : ∀ A ∈ G, A ⊆ Finset.range n ∧ A.card = k) :
    G.card * k.choose t ≤ 2 ^ n * D ^ t := by
  obtain ⟨P, hP⟩ : ∃ P : Finset (Finset ℕ), P = (Finset.range n).powersetCard (k - t) :=
    ⟨_, rfl⟩
  have hdc : ∑ X ∈ P, (G.filter (fun A => X ⊆ A)).card
      = ∑ A ∈ G, (P.filter (fun X => X ⊆ A)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hright : ∀ A ∈ G, (P.filter (fun X => X ⊆ A)).card = k.choose t := by
    intro A hA
    have hsub : P.filter (fun X => X ⊆ A) = A.powersetCard (k - t) := by
      ext X
      simp only [hP, Finset.mem_filter, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨_, h2⟩, h3⟩
        exact ⟨h3, h2⟩
      · rintro ⟨h3, h2⟩
        exact ⟨⟨Finset.Subset.trans h3 (hG A hA).1, h2⟩, h3⟩
    rw [hsub, Finset.card_powersetCard, (hG A hA).2, Nat.choose_symm htk]
  have hleft : ∀ X ∈ P, (G.filter (fun A => X ⊆ A)).card ≤ D ^ t := by
    intro X hX
    rw [hP] at hX
    have hX' := Finset.mem_powersetCard.mp hX
    apply link_bound r D t hD F hfree X (G.filter (fun A => X ⊆ A))
      (Finset.Subset.trans (Finset.filter_subset _ _) hGF)
    intro A hA
    rw [Finset.mem_filter] at hA
    refine ⟨hA.2, ?_⟩
    rw [(hG A hA.1).2, hX'.2]
    omega
  calc G.card * k.choose t = ∑ A ∈ G, (P.filter (fun X => X ⊆ A)).card :=
        (Finset.sum_const_nat hright).symm
    _ = ∑ X ∈ P, (G.filter (fun A => X ⊆ A)).card := hdc.symm
    _ ≤ ∑ X ∈ P, D ^ t := Finset.sum_le_sum hleft
    _ = P.card * D ^ t := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 2 ^ n * D ^ t := by
        refine Nat.mul_le_mul ?_ (le_refl _)
        rw [hP, Finset.card_powersetCard, Finset.card_range]
        exact choose_le_pow2 n (k - t)

theorem main : Hypothesis → Result := by
  intro hyp r
  obtain ⟨C, hC⟩ := hyp r
  obtain ⟨D, hDdef⟩ : ∃ D : ℕ, D = C + 1 := ⟨_, rfl⟩
  have hDpos : 0 < D := by omega
  have hD : ∀ k : ℕ, ∀ F : Finset (Finset ℕ), (∀ A ∈ F, A.card = k) → D ^ k < F.card →
      ∃ S : Finset (Finset ℕ), S ⊆ F ∧ S.card = r ∧ IsSunflowerFamily S := by
    intro k F hF hlt
    exact hC k F hF (lt_of_le_of_lt (Nat.pow_le_pow_left (by omega) k) hlt)
  obtain ⟨L, hL⟩ : ∃ L : ℕ, L = 2 * D := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 2 * D + 1 := ⟨_, rfl⟩
  have hLpos : 0 < L := by omega
  have hmpos : 0 < m := by omega
  refine ⟨L * m, Nat.mul_pos hLpos hmpos, ?_⟩
  intro n F hF hfree
  have hdiv : n / (L * m) = n / L / m := (Nat.div_div_eq_div_mul n L m).symm
  have hlayer : ∀ k : ℕ,
      2 ^ (n / (L * m)) * (F.filter (fun A => A.card = k)).card ≤ 2 ^ n := by
    intro k
    have hGF : F.filter (fun A => A.card = k) ⊆ F := Finset.filter_subset _ _
    have hG : ∀ A ∈ F.filter (fun A => A.card = k), A ⊆ Finset.range n ∧ A.card = k := by
      intro A hA
      rw [Finset.mem_filter] at hA
      exact ⟨hF A hA.1, hA.2⟩
    rcases Nat.lt_or_ge k (n / L) with hk | hk
    · have hcard : (F.filter (fun A => A.card = k)).card ≤ D ^ k := by
        by_contra hlt
        rw [not_le] at hlt
        obtain ⟨S, hS, hScard, hSf⟩ :=
          hD k (F.filter (fun A => A.card = k)) (fun A hA => (hG A hA).2) hlt
        exact hfree S (Finset.Subset.trans hS hGF) hScard hSf
      have h1 : 2 ^ (n / (L * m)) ≤ 2 ^ (n / L) := by
        apply Nat.pow_le_pow_right (by norm_num)
        rw [hdiv]; exact Nat.div_le_self _ _
      have h2 : D ^ k ≤ D ^ (n / L) := Nat.pow_le_pow_right hDpos hk.le
      have h3 : 2 * D ≤ 2 ^ L := by
        have := lt_two_pow' L
        omega
      have h4 : L * (n / L) ≤ n := by
        rw [Nat.mul_comm]; exact Nat.div_mul_le_self n L
      calc 2 ^ (n / (L * m)) * (F.filter (fun A => A.card = k)).card
          ≤ 2 ^ (n / L) * D ^ (n / L) := Nat.mul_le_mul h1 (le_trans hcard h2)
        _ = (2 * D) ^ (n / L) := (mul_pow 2 D (n / L)).symm
        _ ≤ (2 ^ L) ^ (n / L) := Nat.pow_le_pow_left h3 _
        _ = 2 ^ (L * (n / L)) := (pow_mul 2 L (n / L)).symm
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) h4
    · obtain ⟨t, ht⟩ : ∃ t : ℕ, t = k / m := ⟨_, rfl⟩
      have htk : t ≤ k := by rw [ht]; exact Nat.div_le_self k m
      have htm : t * m ≤ k := by rw [ht]; exact Nat.div_mul_le_self k m
      have hch : (2 * D) ^ t ≤ k.choose t := choose_lower (2 * D) m (by omega) t k htm
      have hcount := layer_count r D n k t htk (hD t) F hfree _ hGF hG
      have h1 : (F.filter (fun A => A.card = k)).card * 2 ^ t * D ^ t ≤ 2 ^ n * D ^ t := by
        calc (F.filter (fun A => A.card = k)).card * 2 ^ t * D ^ t
            = (F.filter (fun A => A.card = k)).card * (2 * D) ^ t := by
              rw [mul_pow, ← mul_assoc]
          _ ≤ (F.filter (fun A => A.card = k)).card * k.choose t :=
              Nat.mul_le_mul (le_refl _) hch
          _ ≤ 2 ^ n * D ^ t := hcount
      have h2 : (F.filter (fun A => A.card = k)).card * 2 ^ t ≤ 2 ^ n :=
        le_of_mul_le_mul_right h1 (pow_pos hDpos t)
      have h3 : n / (L * m) ≤ t := by
        rw [hdiv, ht]; exact Nat.div_le_div_right hk
      calc 2 ^ (n / (L * m)) * (F.filter (fun A => A.card = k)).card
          ≤ 2 ^ t * (F.filter (fun A => A.card = k)).card :=
            Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) h3) (le_refl _)
        _ = (F.filter (fun A => A.card = k)).card * 2 ^ t := Nat.mul_comm _ _
        _ ≤ 2 ^ n := h2
  have hsum : F.card = ∑ k ∈ Finset.range (n + 1), (F.filter (fun A => A.card = k)).card := by
    apply Finset.card_eq_sum_card_fiberwise
    intro A hA
    have hA' : A ∈ F := by simpa using hA
    have hle := Finset.card_le_card (hF A hA')
    rw [Finset.card_range] at hle
    have hmem : A.card ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    simpa using hmem
  calc 2 ^ (n / (L * m)) * F.card
      = ∑ k ∈ Finset.range (n + 1),
          2 ^ (n / (L * m)) * (F.filter (fun A => A.card = k)).card := by
        rw [hsum, Finset.mul_sum]
    _ ≤ ∑ k ∈ Finset.range (n + 1), 2 ^ n := Finset.sum_le_sum (fun k _ => hlayer k)
    _ = (n + 1) * 2 ^ n := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
