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
/-- `F` contains no `r` distinct members forming a sunflower. -/
def SunflowerFree (r : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  ∀ S : Finset (Finset ℕ), S ⊆ F → S.card = r → ¬ IsSunflowerFamily S

/-- Sunflower-free families of subsets of an `n`-element set have size at most
`2^(n+1) / 2^(n / M)`, i.e. exponentially smaller than `2^n`. -/
def Result : Prop :=
  ∀ r : ℕ, ∃ M : ℕ, 0 < M ∧ ∀ n : ℕ, ∀ F : Finset (Finset ℕ),
    (∀ A ∈ F, A ⊆ Finset.range n) → SunflowerFree r F →
      F.card * 2 ^ (n / M) ≤ 2 ^ (n + 1)

-- @@ Proof
lemma uniform_bound (h : Hypothesis) (r : ℕ) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ k : ℕ, ∀ G : Finset (Finset ℕ),
      (∀ A ∈ G, A.card = k) → SunflowerFree r G → G.card ≤ D ^ k := by
  obtain ⟨C, hC⟩ := h r
  refine ⟨C + 2, by omega, ?_⟩
  intro k G hG hfree
  by_contra hnot
  have hlt : (C + 2) ^ k < G.card := Nat.lt_of_not_le hnot
  have h1 : C ^ k ≤ (C + 2) ^ k := Nat.pow_le_pow_left (by omega) k
  obtain ⟨S, hS, hcard, hsun⟩ := hC k G hG (lt_of_le_of_lt h1 hlt)
  exact hfree S hS hcard hsun

lemma recover (A D0 : Finset ℕ) : ((A \ D0) ∪ D0) \ D0 = A \ D0 := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_union]
  tauto

lemma sdd (A E : Finset ℕ) (h : E ⊆ A) : A \ (A \ E) = E := by
  ext x
  simp only [Finset.mem_sdiff]
  constructor
  · rintro ⟨hx, hx'⟩
    by_contra hE
    exact hx' ⟨hx, hE⟩
  · intro hx
    exact ⟨h hx, fun h' => h'.2 hx⟩

lemma sdu (A D0 : Finset ℕ) (h : D0 ⊆ A) : (A \ D0) ∪ D0 = A := by
  ext x
  simp only [Finset.mem_union, Finset.mem_sdiff]
  constructor
  · rintro (⟨hx, _⟩ | hx)
    · exact hx
    · exact h hx
  · intro hx
    by_cases hd : x ∈ D0
    · exact Or.inr hd
    · exact Or.inl ⟨hx, hd⟩

lemma link_bound (r D : ℕ)
    (hD : ∀ k : ℕ, ∀ G : Finset (Finset ℕ),
      (∀ A ∈ G, A.card = k) → SunflowerFree r G → G.card ≤ D ^ k)
    (F : Finset (Finset ℕ)) (hF : SunflowerFree r F) (D0 : Finset ℕ) (s : ℕ) :
    (F.filter (fun A => D0 ⊆ A ∧ (A \ D0).card = s)).card ≤ D ^ s := by
  have hinj : Set.InjOn (fun A : Finset ℕ => A \ D0)
      ((F.filter (fun A => D0 ⊆ A ∧ (A \ D0).card = s) : Finset (Finset ℕ)) :
        Set (Finset ℕ)) := by
    intro A hA B hB hAB
    have hA' := (Finset.mem_filter.mp (Finset.mem_coe.mp hA)).2.1
    have hB' := (Finset.mem_filter.mp (Finset.mem_coe.mp hB)).2.1
    have hAB' : A \ D0 = B \ D0 := hAB
    calc A = (A \ D0) ∪ D0 := (sdu A D0 hA').symm
      _ = (B \ D0) ∪ D0 := by rw [hAB']
      _ = B := sdu B D0 hB'
  rw [← Finset.card_image_of_injOn hinj]
  refine hD s _ ?_ ?_
  · intro X hX
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hX
    exact (Finset.mem_filter.mp hA).2.2
  · intro S' hS' hcard hsun
    obtain ⟨Y, hY⟩ := hsun
    have hrec : ∀ X ∈ S', (X ∪ D0) \ D0 = X := by
      intro X hX
      obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp (hS' hX)
      exact recover A D0
    refine hF (S'.image (fun X => X ∪ D0)) ?_ ?_ ?_
    · intro B hB
      obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hB
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp (hS' hX)
      have hA' := Finset.mem_filter.mp hA
      show (A \ D0) ∪ D0 ∈ F
      rw [sdu A D0 hA'.2.1]
      exact hA'.1
    · rw [Finset.card_image_of_injOn]
      · exact hcard
      · intro X hX X' hX' h
        have h' : X ∪ D0 = X' ∪ D0 := h
        rw [← hrec X (Finset.mem_coe.mp hX), ← hrec X' (Finset.mem_coe.mp hX'), h']
    · unfold IsSunflowerFamily
      refine ⟨Y ∪ D0, ?_⟩
      intro B hB B' hB' hne
      obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hB
      obtain ⟨X', hX', rfl⟩ := Finset.mem_image.mp hB'
      have hXX : X ≠ X' := by
        intro h
        apply hne
        rw [h]
      rw [← hY X hX X' hX' hXX]
      show (X ∪ D0) ∩ (X' ∪ D0) = X ∩ X' ∪ D0
      ext x
      simp only [Finset.mem_inter, Finset.mem_union]
      tauto

lemma fiber_count (n s : ℕ) (A : Finset ℕ) (hA : A ⊆ Finset.range n) :
    ((Finset.range n).powerset.filter (fun D0 => D0 ⊆ A ∧ (A \ D0).card = s)).card
      = A.card.choose s := by
  have heq : (Finset.range n).powerset.filter (fun D0 => D0 ⊆ A ∧ (A \ D0).card = s)
      = (A.powersetCard s).image (fun E => A \ E) := by
    ext D0
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image,
      Finset.mem_powersetCard]
    constructor
    · rintro ⟨_, hsub, hcard⟩
      exact ⟨A \ D0, ⟨fun x hx => (Finset.mem_sdiff.mp hx).1, hcard⟩, sdd A D0 hsub⟩
    · rintro ⟨E, ⟨hE, hcard⟩, rfl⟩
      refine ⟨fun x hx => hA (Finset.mem_sdiff.mp hx).1,
        fun x hx => (Finset.mem_sdiff.mp hx).1, ?_⟩
      rw [sdd A E hE, hcard]
  rw [heq, Finset.card_image_of_injOn, Finset.card_powersetCard]
  intro E hE E' hE' h
  have hE1 := (Finset.mem_powersetCard.mp (Finset.mem_coe.mp hE)).1
  have hE2 := (Finset.mem_powersetCard.mp (Finset.mem_coe.mp hE')).1
  have h' : A \ E = A \ E' := h
  calc E = A \ (A \ E) := (sdd A E hE1).symm
    _ = A \ (A \ E') := by rw [h']
    _ = E' := sdd A E' hE2

lemma double_count (r D : ℕ)
    (hD : ∀ k : ℕ, ∀ G : Finset (Finset ℕ),
      (∀ A ∈ G, A.card = k) → SunflowerFree r G → G.card ≤ D ^ k)
    (n s : ℕ) (F : Finset (Finset ℕ))
    (hsub : ∀ A ∈ F, A ⊆ Finset.range n) (hF : SunflowerFree r F) :
    ∑ A ∈ F, A.card.choose s ≤ 2 ^ n * D ^ s := by
  calc ∑ A ∈ F, A.card.choose s
      = ∑ A ∈ F, ∑ D0 ∈ (Finset.range n).powerset,
          (if D0 ⊆ A ∧ (A \ D0).card = s then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro A hA
        rw [← fiber_count n s A (hsub A hA), Finset.card_filter]
    _ = ∑ D0 ∈ (Finset.range n).powerset, ∑ A ∈ F,
          (if D0 ⊆ A ∧ (A \ D0).card = s then 1 else 0) := Finset.sum_comm
    _ = ∑ D0 ∈ (Finset.range n).powerset,
          (F.filter (fun A => D0 ⊆ A ∧ (A \ D0).card = s)).card := by
        apply Finset.sum_congr rfl
        intro D0 _
        rw [Finset.card_filter]
    _ ≤ ∑ D0 ∈ (Finset.range n).powerset, D ^ s := by
        apply Finset.sum_le_sum
        intro D0 _
        exact link_bound r D hD F hF D0 s
    _ = 2 ^ n * D ^ s := by
        rw [Finset.sum_const, Finset.card_powerset, Finset.card_range, smul_eq_mul]

lemma choose_mul_ge (m : ℕ) : ∀ s : ℕ, m ^ s ≤ (m * s).choose s
  | 0 => by simp
  | s + 1 => by
    have ih := choose_mul_ge m s
    have hv : (m * s).choose s * m.choose 1 ≤ (m * s + m).choose (s + 1) := by
      rw [Nat.add_choose_eq]
      refine Finset.single_le_sum
        (f := fun ij : ℕ × ℕ => (m * s).choose ij.1 * m.choose ij.2)
        (a := (s, 1)) (fun _ _ => Nat.zero_le _) ?_
      simp
    calc m ^ (s + 1) = m ^ s * m := pow_succ m s
      _ ≤ (m * s).choose s * m := Nat.mul_le_mul ih (le_refl m)
      _ = (m * s).choose s * m.choose 1 := by rw [Nat.choose_one_right]
      _ ≤ (m * s + m).choose (s + 1) := hv
      _ = (m * (s + 1)).choose (s + 1) := by rw [Nat.mul_add, Nat.mul_one]

lemma small_bound (r D : ℕ) (hD2 : 2 ≤ D)
    (hD : ∀ k : ℕ, ∀ G : Finset (Finset ℕ),
      (∀ A ∈ G, A.card = k) → SunflowerFree r G → G.card ≤ D ^ k)
    (F : Finset (Finset ℕ)) (hF : SunflowerFree r F) :
    ∀ T : ℕ, (F.filter (fun A => A.card < T)).card ≤ D ^ T
  | 0 => by simp
  | T + 1 => by
    have ih := small_bound r D hD2 hD F hF T
    have hlayer : (F.filter (fun A => A.card = T)).card ≤ D ^ T := by
      refine hD T _ ?_ ?_
      · intro A hA
        exact (Finset.mem_filter.mp hA).2
      · intro S hS hc hs
        exact hF S (fun x hx => (Finset.mem_filter.mp (hS hx)).1) hc hs
    have hsplit : F.filter (fun A => A.card < T + 1)
        = F.filter (fun A => A.card < T) ∪ F.filter (fun A => A.card = T) := by
      ext A
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases h : A.card = T
        · exact Or.inr ⟨h1, h⟩
        · exact Or.inl ⟨h1, by omega⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, by omega⟩
        · exact ⟨h1, by omega⟩
    have hmul : D ^ T * 2 ≤ D ^ T * D := Nat.mul_le_mul (le_refl (D ^ T)) hD2
    calc (F.filter (fun A => A.card < T + 1)).card
        ≤ (F.filter (fun A => A.card < T)).card
            + (F.filter (fun A => A.card = T)).card := by
          rw [hsplit]
          exact Finset.card_union_le _ _
      _ ≤ D ^ T + D ^ T := Nat.add_le_add ih hlayer
      _ ≤ D ^ (T + 1) := by
          rw [pow_succ]
          linarith

lemma le_two_pow : ∀ D : ℕ, D ≤ 2 ^ D
  | 0 => by norm_num
  | D + 1 => by
    have ih := le_two_pow D
    have hp : 0 < 2 ^ D := pow_pos (by norm_num) D
    have hp' : 1 ≤ 2 ^ D := hp
    rw [pow_succ]
    linarith

lemma core (r D : ℕ) (hD2 : 2 ≤ D)
    (hD : ∀ k : ℕ, ∀ G : Finset (Finset ℕ),
      (∀ A ∈ G, A.card = k) → SunflowerFree r G → G.card ≤ D ^ k)
    (n q : ℕ) (hq : (2 * D * D + 1) * q ≤ n)
    (F : Finset (Finset ℕ)) (hsub : ∀ A ∈ F, A ⊆ Finset.range n)
    (hF : SunflowerFree r F) :
    F.card * 2 ^ q ≤ 2 ^ (n + 1) := by
  have hS := small_bound r D hD2 hD F hF (2 * D * q)
  have hL : (F.filter (fun A => 2 * D * q ≤ A.card)).card * 2 ^ q ≤ 2 ^ n := by
    have h1 : ∑ A ∈ F.filter (fun A => 2 * D * q ≤ A.card), (2 * D) ^ q
        ≤ ∑ A ∈ F.filter (fun A => 2 * D * q ≤ A.card), A.card.choose q := by
      apply Finset.sum_le_sum
      intro A hA
      exact (choose_mul_ge (2 * D) q).trans
        (Nat.choose_le_choose q (Finset.mem_filter.mp hA).2)
    rw [Finset.sum_const, smul_eq_mul] at h1
    have h2 : ∑ A ∈ F.filter (fun A => 2 * D * q ≤ A.card), A.card.choose q
        ≤ ∑ A ∈ F, A.card.choose q :=
      Finset.sum_le_sum_of_subset (fun x hx => (Finset.mem_filter.mp hx).1)
    have h3 := double_count r D hD n q F hsub hF
    have h4 : (F.filter (fun A => 2 * D * q ≤ A.card)).card * 2 ^ q * D ^ q
        ≤ 2 ^ n * D ^ q := by
      calc (F.filter (fun A => 2 * D * q ≤ A.card)).card * 2 ^ q * D ^ q
          = (F.filter (fun A => 2 * D * q ≤ A.card)).card * (2 * D) ^ q := by
            rw [mul_pow]
            ring
        _ ≤ 2 ^ n * D ^ q := h1.trans (h2.trans h3)
    exact Nat.le_of_mul_le_mul_right h4 (pow_pos (by omega) q)
  have hsmallexp : D ^ (2 * D * q) * 2 ^ q ≤ 2 ^ n := by
    calc D ^ (2 * D * q) * 2 ^ q ≤ (2 ^ D) ^ (2 * D * q) * 2 ^ q :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (le_two_pow D) _) (le_refl _)
      _ = 2 ^ (D * (2 * D * q) + q) := by rw [← pow_mul, ← pow_add]
      _ ≤ 2 ^ n := by
          apply Nat.pow_le_pow_right (by norm_num)
          have e : D * (2 * D * q) + q = (2 * D * D + 1) * q := by ring
          rw [e]
          exact hq
  have hcov : F ⊆ F.filter (fun A => A.card < 2 * D * q)
      ∪ F.filter (fun A => 2 * D * q ≤ A.card) := by
    intro A hA
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases h : A.card < 2 * D * q
    · exact Or.inl ⟨hA, h⟩
    · exact Or.inr ⟨hA, Nat.le_of_not_lt h⟩
  have hcard := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
  calc F.card * 2 ^ q
      ≤ ((F.filter (fun A => A.card < 2 * D * q)).card
        + (F.filter (fun A => 2 * D * q ≤ A.card)).card) * 2 ^ q :=
          Nat.mul_le_mul hcard (le_refl _)
    _ = (F.filter (fun A => A.card < 2 * D * q)).card * 2 ^ q
        + (F.filter (fun A => 2 * D * q ≤ A.card)).card * 2 ^ q := by ring
    _ ≤ D ^ (2 * D * q) * 2 ^ q + 2 ^ n :=
          Nat.add_le_add (Nat.mul_le_mul hS (le_refl _)) hL
    _ ≤ 2 ^ n + 2 ^ n := Nat.add_le_add hsmallexp (le_refl _)
    _ = 2 ^ (n + 1) := by
          rw [pow_succ]
          ring

theorem main : Hypothesis → Result := by
  intro h r
  obtain ⟨D, hD2, hD⟩ := uniform_bound h r
  refine ⟨2 * D * D + 1, Nat.succ_pos _, ?_⟩
  intro n F hsub hF
  refine core r D hD2 hD n (n / (2 * D * D + 1)) ?_ F hsub hF
  exact (Nat.mul_comm _ _).trans_le (Nat.div_mul_le_self n _)
