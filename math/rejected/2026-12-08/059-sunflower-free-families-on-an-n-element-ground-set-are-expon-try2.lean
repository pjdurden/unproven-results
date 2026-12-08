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
/-- `S` is a sunflower: all pairwise intersections of distinct members coincide. -/
def IsSunflowerFam (S : Finset (Finset ℕ)) : Prop :=
  ∃ Y : Finset ℕ, ∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∩ B = Y

/-- `F` contains no `r` distinct members forming a sunflower. -/
def SunflowerFree (r : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  ∀ S ⊆ F, S.card = r → ¬ IsSunflowerFam S

/-- Weak sunflower property: an `r`-sunflower-free family of subsets of an
`n`-element set is an exponentially small fraction of all `2^n` subsets. -/
def Result : Prop :=
  ∀ r : ℕ, ∃ c : ℕ, 0 < c ∧ ∀ n : ℕ, ∀ F : Finset (Finset ℕ),
    F ⊆ (Finset.range n).powerset → SunflowerFree r F →
      F.card * 2 ^ (n / c) ≤ c * (n + 1) * 2 ^ n

-- @@ Proof
lemma lt_two_pow' (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; omega

lemma choose_le_two_pow' (n m : ℕ) : n.choose m ≤ 2 ^ n := by
  by_cases h : m ≤ n
  · rw [← Nat.sum_range_choose n]
    exact Finset.single_le_sum (f := fun i => n.choose i) (fun i _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le h))
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _

lemma pow_le_choose' (B : ℕ) : ∀ s k : ℕ, (B + 1) * s ≤ k → B ^ s ≤ k.choose s := by
  intro s
  induction s with
  | zero => intro k _; simp
  | succ s ih =>
    intro k hk
    have hk' : (B + 1) * s ≤ k := le_trans (Nat.mul_le_mul_left _ (Nat.le_succ s)) hk
    have h1 := ih k hk'
    have h2 : B * (s + 1) ≤ k - s := by
      have e : (B + 1) * (s + 1) = B * (s + 1) + (s + 1) := by ring
      rw [e] at hk
      generalize B * (s + 1) = x at hk ⊢
      omega
    have h3 : B ^ (s + 1) * (s + 1) ≤ k.choose (s + 1) * (s + 1) := by
      rw [Nat.choose_succ_right_eq]
      calc B ^ (s + 1) * (s + 1) = B ^ s * (B * (s + 1)) := by ring
        _ ≤ k.choose s * (k - s) := Nat.mul_le_mul h1 h2
    exact Nat.le_of_mul_le_mul_right h3 (Nat.succ_pos s)

lemma uniform_bound {r a : ℕ}
    (hC : ∀ k : ℕ, ∀ F : Finset (Finset ℕ), (∀ A ∈ F, A.card = k) → a ^ k < F.card →
      ∃ S : Finset (Finset ℕ), S ⊆ F ∧ S.card = r ∧ IsSunflowerFamily S)
    (k : ℕ) (G : Finset (Finset ℕ)) (hG : ∀ A ∈ G, A.card = k)
    (hfree : SunflowerFree r G) :
    G.card ≤ 2 ^ (a * k) := by
  unfold SunflowerFree at hfree
  by_contra h
  have h' : 2 ^ (a * k) < G.card := Nat.lt_of_not_le h
  have hle : a ^ k ≤ 2 ^ (a * k) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (lt_two_pow' a).le k
  obtain ⟨S, hS, hcard, hsun⟩ := hC k G hG (lt_of_le_of_lt hle h')
  exact hfree S hS hcard hsun

lemma link_card (F : Finset (Finset ℕ)) (T : Finset ℕ) :
    ((F.filter (fun A => T ⊆ A)).image (fun A => A \ T)).card
      = (F.filter (fun A => T ⊆ A)).card := by
  apply Finset.card_image_of_injOn
  intro A hA A' hA' h
  have hA1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hA)).2
  have hA2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hA')).2
  have h' : A \ T ∪ T = A' \ T ∪ T := congrArg (fun X => X ∪ T) h
  rwa [Finset.sdiff_union_of_subset hA1, Finset.sdiff_union_of_subset hA2] at h'

lemma link_free {r : ℕ} {F : Finset (Finset ℕ)} (hF : SunflowerFree r F) (T : Finset ℕ) :
    SunflowerFree r ((F.filter (fun A => T ⊆ A)).image (fun A => A \ T)) := by
  unfold SunflowerFree at hF ⊢
  intro S hS hcard hsun
  obtain ⟨Y, hY⟩ : ∃ Y : Finset ℕ, ∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∩ B = Y := hsun
  have hdisj : ∀ B ∈ S, (B ∪ T) \ T = B := by
    intro B hB
    obtain ⟨A, -, rfl⟩ := Finset.mem_image.1 (hS hB)
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  have h1 : S.image (fun B => B ∪ T) ⊆ F := by
    intro X hX
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 hX
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 (hS hB)
    rw [Finset.mem_filter] at hA
    show A \ T ∪ T ∈ F
    rw [Finset.sdiff_union_of_subset hA.2]
    exact hA.1
  have h2 : (S.image (fun B => B ∪ T)).card = r := by
    rw [Finset.card_image_of_injOn]
    · exact hcard
    · intro B hB B' hB' h
      have h' : (B ∪ T) \ T = (B' ∪ T) \ T := congrArg (fun X => X \ T) h
      rwa [hdisj B hB, hdisj B' hB'] at h'
  have h3 : IsSunflowerFam (S.image (fun B => B ∪ T)) := by
    unfold IsSunflowerFam
    refine ⟨Y ∪ T, ?_⟩
    intro X hX X' hX' hne
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 hX
    obtain ⟨B', hB', rfl⟩ := Finset.mem_image.1 hX'
    have hBB : B ≠ B' := fun h => hne (by rw [h])
    show (B ∪ T) ∩ (B' ∪ T) = Y ∪ T
    rw [← hY B hB B' hB' hBB]
    ext x
    simp only [Finset.mem_inter, Finset.mem_union]
    tauto
  exact hF _ h1 h2 h3

lemma layer_bound {r a n k s : ℕ}
    (hC : ∀ k : ℕ, ∀ F : Finset (Finset ℕ), (∀ A ∈ F, A.card = k) → a ^ k < F.card →
      ∃ S : Finset (Finset ℕ), S ⊆ F ∧ S.card = r ∧ IsSunflowerFamily S)
    (G : Finset (Finset ℕ)) (hGsub : G ⊆ (Finset.range n).powerset)
    (hG : ∀ A ∈ G, A.card = k) (hfree : SunflowerFree r G) (hs : s ≤ k) :
    G.card * k.choose s ≤ 2 ^ n * 2 ^ (a * s) := by
  obtain ⟨P, hP⟩ : ∃ P, P = Finset.powersetCard (k - s) (Finset.range n) := ⟨_, rfl⟩
  have hdc : ∑ T ∈ P, (G.filter (fun A => T ⊆ A)).card
      = ∑ A ∈ G, (P.filter (fun T => T ⊆ A)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hright : ∑ A ∈ G, (P.filter (fun T => T ⊆ A)).card = G.card * k.choose s := by
    apply Finset.sum_const_nat
    intro A hA
    have hAsub : A ⊆ Finset.range n := Finset.mem_powerset.1 (hGsub hA)
    have heq : P.filter (fun T => T ⊆ A) = Finset.powersetCard (k - s) A := by
      ext T
      simp only [hP, Finset.mem_filter, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨_, h⟩, h'⟩
        exact ⟨h', h⟩
      · rintro ⟨h', h⟩
        exact ⟨⟨h'.trans hAsub, h⟩, h'⟩
    rw [heq, Finset.card_powersetCard, hG A hA, Nat.choose_symm hs]
  have hleft : ∑ T ∈ P, (G.filter (fun A => T ⊆ A)).card ≤ P.card * 2 ^ (a * s) := by
    calc ∑ T ∈ P, (G.filter (fun A => T ⊆ A)).card ≤ ∑ T ∈ P, 2 ^ (a * s) := by
          apply Finset.sum_le_sum
          intro T hT
          rw [hP] at hT
          have hTcard : T.card = k - s := (Finset.mem_powersetCard.1 hT).2
          rw [← link_card G T]
          apply uniform_bound hC s
          · intro B hB
            obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hB
            have hA' := Finset.mem_filter.1 hA
            have h1 := Finset.card_sdiff_add_card_eq_card hA'.2
            have h2 := hG A hA'.1
            show (A \ T).card = s
            omega
          · exact link_free hfree T
      _ = P.card * 2 ^ (a * s) := by rw [Finset.sum_const, smul_eq_mul]
  have hPcard : P.card ≤ 2 ^ n := by
    rw [hP, Finset.card_powersetCard, Finset.card_range]
    exact choose_le_two_pow' n (k - s)
  calc G.card * k.choose s = ∑ A ∈ G, (P.filter (fun T => T ⊆ A)).card := hright.symm
    _ = ∑ T ∈ P, (G.filter (fun A => T ⊆ A)).card := hdc.symm
    _ ≤ P.card * 2 ^ (a * s) := hleft
    _ ≤ 2 ^ n * 2 ^ (a * s) := Nat.mul_le_mul_right _ hPcard

theorem main : Hypothesis → Result := by
  intro hyp r
  obtain ⟨a, hC⟩ := hyp r
  refine ⟨a * (2 ^ (a + 1) + 1) + 1, Nat.succ_pos _, ?_⟩
  intro n F hF hfree
  set c := a * (2 ^ (a + 1) + 1) + 1 with hc
  set q := n / c with hq
  have hcq : c * q ≤ n := by rw [mul_comm]; exact Nat.div_mul_le_self n c
  have hcpos : 0 < c := by rw [hc]; exact Nat.succ_pos _
  have hlayer : ∀ k ∈ Finset.range (n + 1),
      (F.filter (fun A => A.card = k)).card * 2 ^ q ≤ c * 2 ^ n := by
    intro k _
    set G := F.filter (fun A => A.card = k) with hGdef
    have hGsub : G ⊆ (Finset.range n).powerset := (Finset.filter_subset _ _).trans hF
    have hGk : ∀ A ∈ G, A.card = k := fun A hA => (Finset.mem_filter.1 hA).2
    have hGfree : SunflowerFree r G := by
      unfold SunflowerFree at hfree ⊢
      intro S hS
      exact hfree S (hS.trans (Finset.filter_subset _ _))
    have h2n : 2 ^ n ≤ c * 2 ^ n := Nat.le_mul_of_pos_left _ hcpos
    by_cases hk : (2 ^ (a + 1) + 1) * q ≤ k
    · have hsk : q ≤ k := le_trans (Nat.le_mul_of_pos_left q (by positivity)) hk
      have hb := layer_bound hC G hGsub hGk hGfree hsk
      have hch := pow_le_choose' (2 ^ (a + 1)) q k hk
      have e : (2 ^ (a + 1)) ^ q = 2 ^ q * 2 ^ (a * q) := by
        rw [← pow_mul, ← pow_add]; congr 1; ring
      rw [e] at hch
      have hmain : G.card * 2 ^ q * 2 ^ (a * q) ≤ 2 ^ n * 2 ^ (a * q) := by
        calc G.card * 2 ^ q * 2 ^ (a * q) = G.card * (2 ^ q * 2 ^ (a * q)) := by ring
          _ ≤ G.card * k.choose q := Nat.mul_le_mul_left _ hch
          _ ≤ 2 ^ n * 2 ^ (a * q) := hb
      have h3 := Nat.le_of_mul_le_mul_right hmain (by positivity)
      exact h3.trans h2n
    · have hk' : k < (2 ^ (a + 1) + 1) * q := Nat.lt_of_not_le hk
      have hb := uniform_bound hC k G hGk hGfree
      have hexp : a * k + q ≤ n := by
        have h4 : a * k ≤ a * ((2 ^ (a + 1) + 1) * q) := Nat.mul_le_mul_left _ hk'.le
        have e : c * q = a * ((2 ^ (a + 1) + 1) * q) + q := by rw [hc]; ring
        omega
      calc G.card * 2 ^ q ≤ 2 ^ (a * k) * 2 ^ q := Nat.mul_le_mul_right _ hb
        _ = 2 ^ (a * k + q) := (pow_add _ _ _).symm
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hexp
        _ ≤ c * 2 ^ n := h2n
  have hsum : F.card = ∑ k ∈ Finset.range (n + 1), (F.filter (fun A => A.card = k)).card := by
    refine Finset.card_eq_sum_card_fiberwise (f := fun A : Finset ℕ => A.card) ?_
    intro A hA
    have hsub : A ⊆ Finset.range n := Finset.mem_powerset.1 (hF hA)
    have h' := Finset.card_le_card hsub
    rw [Finset.card_range] at h'
    show A.card ∈ Finset.range (n + 1)
    exact Finset.mem_range.2 (by omega)
  calc F.card * 2 ^ q
      = ∑ k ∈ Finset.range (n + 1), (F.filter (fun A => A.card = k)).card * 2 ^ q := by
        rw [hsum, Finset.sum_mul]
    _ ≤ ∑ k ∈ Finset.range (n + 1), c * 2 ^ n := Finset.sum_le_sum hlayer
    _ = c * (n + 1) * 2 ^ n := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring
