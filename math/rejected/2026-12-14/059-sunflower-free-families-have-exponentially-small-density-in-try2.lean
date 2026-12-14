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
/-- For every `r` there is `M > 0` such that any family of `k`-subsets of
`{0, …, n-1}` with `2k ≤ n` containing no `r` distinct sets forming a sunflower
has density at most `2 ^ (-(k / M))` in the `k`-th layer. -/
def Result : Prop :=
  ∀ r : ℕ, ∃ M : ℕ, 0 < M ∧ ∀ n k : ℕ, 2 * k ≤ n →
    ∀ F : Finset (Finset ℕ), F ⊆ (Finset.range n).powersetCard k →
      (∀ S ⊆ F, S.card = r → ¬ IsSunflowerFamily S) →
        F.card * 2 ^ (k / M) ≤ n.choose k

-- @@ Proof
lemma succ_mul_choose_aux (N s : ℕ) :
    (N + 1) * N.choose s = (N + 1).choose (s + 1) * (s + 1) := by
  first
  | exact Nat.succ_mul_choose_eq N s
  | exact Nat.add_one_mul_choose_eq N s
  | (have hcm : (N + 1).choose (s + 1) * (s + 1).choose 1
        = (N + 1).choose 1 * (N + 1 - 1).choose (s + 1 - 1) := by
        first
        | exact Nat.choose_mul (by omega)
        | exact Nat.choose_mul (by omega) (by omega)
     rw [Nat.choose_one_right, Nat.choose_one_right, Nat.add_sub_cancel,
       Nat.add_sub_cancel] at hcm
     exact hcm.symm)

lemma pow_le_choose_aux (m : ℕ) (hm : 0 < m) (s : ℕ) :
    ∀ N : ℕ, m * s ≤ N → m ^ s ≤ N.choose s := by
  induction s with
  | zero => intro N _; simp
  | succ s ih =>
    intro N h
    cases N with
    | zero =>
      have hp : 0 < m * (s + 1) := Nat.mul_pos hm (Nat.succ_pos s)
      exact absurd h (Nat.not_le.mpr hp)
    | succ N' =>
      have h1 : m * s ≤ N' := by nlinarith
      have ih' := ih N' h1
      have key : (N' + 1) * N'.choose s = (N' + 1).choose (s + 1) * (s + 1) :=
        succ_mul_choose_aux N' s
      have h2 : m ^ (s + 1) * (s + 1) ≤ (N' + 1).choose (s + 1) * (s + 1) := by
        calc m ^ (s + 1) * (s + 1) = m ^ s * (m * (s + 1)) := by ring
          _ ≤ N'.choose s * (N' + 1) := Nat.mul_le_mul ih' h
          _ = (N' + 1) * N'.choose s := by ring
          _ = (N' + 1).choose (s + 1) * (s + 1) := key
      exact Nat.le_of_mul_le_mul_right h2 (Nat.succ_pos s)

theorem main : Hypothesis → Result := by
  intro hH r
  obtain ⟨C, hC⟩ := hH r
  obtain ⟨D, hD⟩ : ∃ D, D = C + 1 := ⟨_, rfl⟩
  refine ⟨2 * D, by omega, ?_⟩
  intro n k hnk F hF hfree
  obtain ⟨s, hs_def⟩ : ∃ s, s = k / (2 * D) := ⟨_, rfl⟩
  rw [← hs_def]
  have hs : s ≤ k := by rw [hs_def]; exact Nat.div_le_self _ _
  have hsD : 2 * D * s ≤ k := by rw [hs_def]; exact Nat.mul_div_le k (2 * D)
  obtain ⟨t, ht⟩ : ∃ t, t = k - s := ⟨_, rfl⟩
  have htk : t ≤ k := by omega
  have hFk : ∀ A ∈ F, A.card = k := fun A hA => (Finset.mem_powersetCard.mp (hF hA)).2
  have hFn : ∀ A ∈ F, A ⊆ Finset.range n := fun A hA => (Finset.mem_powersetCard.mp (hF hA)).1
  have hDpos : 0 < D := by omega
  -- link bound
  have link : ∀ T ∈ (Finset.range n).powersetCard t,
      (F.filter (fun A => T ⊆ A)).card ≤ D ^ s := by
    intro T hT
    have hTcard : T.card = t := (Finset.mem_powersetCard.mp hT).2
    obtain ⟨G, hG⟩ : ∃ G, G = (F.filter (fun A => T ⊆ A)).image (fun A => A \ T) :=
      ⟨_, rfl⟩
    have hinj : Set.InjOn (fun A => A \ T)
        ((F.filter (fun A => T ⊆ A) : Finset (Finset ℕ)) : Set (Finset ℕ)) := by
      intro A hA B hB hAB
      have hA' := (Finset.mem_filter.mp (Finset.mem_coe.mp hA)).2
      have hB' := (Finset.mem_filter.mp (Finset.mem_coe.mp hB)).2
      have hAB' : A \ T = B \ T := hAB
      calc A = A \ T ∪ T := (Finset.sdiff_union_of_subset hA').symm
        _ = B \ T ∪ T := by rw [hAB']
        _ = B := Finset.sdiff_union_of_subset hB'
    have hGcard : G.card = (F.filter (fun A => T ⊆ A)).card := by
      rw [hG]; exact Finset.card_image_of_injOn hinj
    have hGsize : ∀ B ∈ G, B.card = s := by
      intro B hB
      rw [hG] at hB
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hB
      have hA2 := Finset.mem_filter.mp hA
      have h3 := Finset.card_sdiff_add_card_eq_card hA2.2
      have hk := hFk A hA2.1
      omega
    have hdisj : ∀ B ∈ G, ∀ x ∈ B, x ∉ T := by
      intro B hB x hx
      rw [hG] at hB
      obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hB
      exact (Finset.mem_sdiff.mp hx).2
    have hlift : ∀ B ∈ G, B ∪ T ∈ F := by
      intro B hB
      rw [hG] at hB
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hB
      have hA2 := Finset.mem_filter.mp hA
      rw [Finset.sdiff_union_of_subset hA2.2]
      exact hA2.1
    by_contra hlt0
    have hlt : D ^ s < (F.filter (fun A => T ⊆ A)).card := not_le.mp hlt0
    have hlt' : C ^ s < G.card := by
      rw [hGcard]
      calc C ^ s ≤ D ^ s := Nat.pow_le_pow_left (by omega) s
        _ < _ := hlt
    obtain ⟨S, hSG, hScard, hSf⟩ := hC s G hGsize hlt'
    unfold IsSunflowerFamily at hSf
    obtain ⟨Y, hY⟩ := hSf
    have hinjS : Set.InjOn (fun B => B ∪ T) (S : Set (Finset ℕ)) := by
      intro B hB B' hB' h
      have hB1 := hdisj B (hSG (Finset.mem_coe.mp hB))
      have hB2 := hdisj B' (hSG (Finset.mem_coe.mp hB'))
      have h' : B ∪ T = B' ∪ T := h
      ext x
      have hx := Finset.ext_iff.mp h' x
      rw [Finset.mem_union, Finset.mem_union] at hx
      constructor
      · intro hxB
        rcases hx.mp (Or.inl hxB) with h1 | h1
        · exact h1
        · exact absurd h1 (hB1 x hxB)
      · intro hxB
        rcases hx.mpr (Or.inl hxB) with h1 | h1
        · exact h1
        · exact absurd h1 (hB2 x hxB)
    have hsub : S.image (fun B => B ∪ T) ⊆ F := by
      intro A hA
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
      exact hlift B (hSG hB)
    have hcard : (S.image (fun B => B ∪ T)).card = r := by
      rw [Finset.card_image_of_injOn hinjS]; exact hScard
    have hsf : IsSunflowerFamily (S.image (fun B => B ∪ T)) := by
      unfold IsSunflowerFamily
      refine ⟨Y ∪ T, ?_⟩
      intro A hA A' hA' hne
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨B', hB', rfl⟩ := Finset.mem_image.mp hA'
      have hBB : B ≠ B' := fun h => hne (by rw [h])
      have hYe := hY B hB B' hB' hBB
      show (B ∪ T) ∩ (B' ∪ T) = Y ∪ T
      rw [← hYe]
      ext x
      simp only [Finset.mem_union, Finset.mem_inter]
      tauto
    exact hfree _ hsub hcard hsf
  -- double counting
  have h1 : ∀ A ∈ F, ((Finset.range n).powersetCard t).filter (fun T => T ⊆ A)
      = A.powersetCard t := by
    intro A hA
    ext T
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩
      exact ⟨h3, h2⟩
    · rintro ⟨h3, h2⟩
      exact ⟨⟨h3.trans (hFn A hA), h2⟩, h3⟩
  have e2 : ∑ A ∈ F, (((Finset.range n).powersetCard t).filter (fun T => T ⊆ A)).card
      = ∑ T ∈ (Finset.range n).powersetCard t, (F.filter (fun A => T ⊆ A)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have e1 : ∑ A ∈ F, (((Finset.range n).powersetCard t).filter (fun T => T ⊆ A)).card
      = F.card * k.choose t := by
    have hc : ∀ A ∈ F,
        (((Finset.range n).powersetCard t).filter (fun T => T ⊆ A)).card = k.choose t :=
      fun A hA => by rw [h1 A hA, Finset.card_powersetCard, hFk A hA]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul]
  have e3 : ∑ T ∈ (Finset.range n).powersetCard t, (F.filter (fun A => T ⊆ A)).card
      ≤ n.choose t * D ^ s := by
    calc _ ≤ ∑ T ∈ (Finset.range n).powersetCard t, D ^ s := Finset.sum_le_sum link
      _ = n.choose t * D ^ s := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, Finset.card_range]
  have dc : F.card * k.choose t ≤ n.choose t * D ^ s := by
    rw [← e1, e2]; exact e3
  -- binomial identity and final estimate
  have hchoose : n.choose k * k.choose t = n.choose t * (n - t).choose (k - t) := by
    first
    | exact Nat.choose_mul htk
    | exact Nat.choose_mul (by omega) htk
  have hkt : k - t = s := by omega
  rw [hkt] at hchoose
  have hpos : 0 < k.choose t := Nat.choose_pos htk
  have hB : (2 * D) ^ s ≤ (n - t).choose s :=
    pow_le_choose_aux (2 * D) (by omega) s (n - t) (le_trans hsD (by omega))
  have h4 : F.card * (n - t).choose s ≤ n.choose k * D ^ s := by
    have h5 : F.card * (n - t).choose s * k.choose t ≤ n.choose k * D ^ s * k.choose t := by
      calc F.card * (n - t).choose s * k.choose t
          = (F.card * k.choose t) * (n - t).choose s := by ring
        _ ≤ (n.choose t * D ^ s) * (n - t).choose s := Nat.mul_le_mul dc le_rfl
        _ = (n.choose t * (n - t).choose s) * D ^ s := by ring
        _ = (n.choose k * k.choose t) * D ^ s := by rw [hchoose]
        _ = n.choose k * D ^ s * k.choose t := by ring
    exact Nat.le_of_mul_le_mul_right h5 hpos
  have h6 : F.card * 2 ^ s * D ^ s ≤ n.choose k * D ^ s := by
    calc F.card * 2 ^ s * D ^ s = F.card * (2 * D) ^ s := by
          rw [mul_pow, mul_assoc]
      _ ≤ F.card * (n - t).choose s := Nat.mul_le_mul le_rfl hB
      _ ≤ _ := h4
  exact Nat.le_of_mul_le_mul_right h6 (pow_pos hDpos s)
