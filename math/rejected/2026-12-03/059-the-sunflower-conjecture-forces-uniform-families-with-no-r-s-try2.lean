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

/-- Exponentially small density of sunflower-free uniform families: an
`r`-sunflower-free family of `k`-subsets of `{0,…,n-1}` has at most a `2^{-s}`
fraction of all `k`-subsets, whenever `s ≤ k` and `D * s ≤ n - k`. -/
def Result : Prop :=
  ∀ r : ℕ, ∃ D : ℕ, 0 < D ∧ ∀ n k s : ℕ, ∀ F : Finset (Finset ℕ),
    F ⊆ Finset.powersetCard k (Finset.range n) → SunflowerFree r F →
    s ≤ k → D * s ≤ n - k → F.card * 2 ^ s ≤ n.choose k

-- @@ Proof
theorem wild_succ_mul_choose (m s : ℕ) :
    (m + 1) * m.choose s = (m + 1).choose (s + 1) * (s + 1) := by
  first
  | exact Nat.add_one_mul_choose_eq m s
  | exact Nat.succ_mul_choose_eq m s
  | exact Nat.add_one_mul_choose_eq (n := m) (k := s)

theorem pow_le_choose_aux (B : ℕ) : ∀ s m : ℕ, B * s ≤ m → B ^ s ≤ m.choose s := by
  intro s
  induction s with
  | zero => intro m _; simp
  | succ s ih =>
    intro m hm
    rcases Nat.eq_zero_or_pos B with hB | hB
    · subst hB; simp
    cases m with
    | zero =>
      exfalso
      have : B * (s + 1) ≥ 1 := Nat.mul_pos hB (Nat.succ_pos s)
      omega
    | succ m =>
      have hm' : B * s ≤ m := by
        have : B * (s + 1) = B * s + B := by ring
        omega
      have h1 := ih m hm'
      have key : (m + 1) * m.choose s = (m + 1).choose (s + 1) * (s + 1) :=
        wild_succ_mul_choose m s
      have h2 : B ^ (s + 1) * (s + 1) ≤ (m + 1).choose (s + 1) * (s + 1) := by
        rw [← key]
        calc B ^ (s + 1) * (s + 1) = B ^ s * (B * (s + 1)) := by ring
          _ ≤ m.choose s * (m + 1) := Nat.mul_le_mul h1 hm
          _ = (m + 1) * m.choose s := by ring
      exact le_of_mul_le_mul_right h2 (Nat.succ_pos s)

theorem wild_sdiff_union {A T : Finset ℕ} (h : T ⊆ A) : (A \ T) ∪ T = A := by
  ext x
  constructor
  · intro hx
    rcases Finset.mem_union.mp hx with h' | h'
    · exact (Finset.mem_sdiff.mp h').1
    · exact h h'
  · intro hx
    by_cases hT : x ∈ T
    · exact Finset.mem_union.mpr (Or.inr hT)
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hx, hT⟩))

theorem wild_card_sdiff {A T : Finset ℕ} (h : T ⊆ A) :
    (A \ T).card + T.card = A.card := by
  have hi : (A \ T) ∩ T = ∅ := by
    ext x
    constructor
    · intro hx
      have hx' := Finset.mem_inter.mp hx
      exact absurd hx'.2 (Finset.mem_sdiff.mp hx'.1).2
    · intro hx
      simp at hx
  have h2 := Finset.card_union_add_card_inter (s := A \ T) (t := T)
  rw [wild_sdiff_union h, hi, Finset.card_empty] at h2
  omega

theorem link_card_le (r C : ℕ)
    (hC : ∀ k : ℕ, ∀ F : Finset (Finset ℕ),
      (∀ A ∈ F, A.card = k) → C ^ k < F.card →
        ∃ S : Finset (Finset ℕ), S ⊆ F ∧ S.card = r ∧ IsSunflowerFamily S)
    (F : Finset (Finset ℕ)) (k : ℕ) (hF : ∀ A ∈ F, A.card = k)
    (hfree : SunflowerFree r F) (T : Finset ℕ) :
    (F.filter (fun A => T ⊆ A)).card ≤ C ^ (k - T.card) := by
  unfold SunflowerFree at hfree
  obtain ⟨G, hG⟩ : ∃ G, G = F.filter (fun A => T ⊆ A) := ⟨_, rfl⟩
  rw [← hG]
  have hmemG : ∀ A, A ∈ G ↔ A ∈ F ∧ T ⊆ A := by
    intro A; rw [hG, Finset.mem_filter]
  have hinj : Set.InjOn (fun A : Finset ℕ => A \ T) (G : Set (Finset ℕ)) := by
    intro A hA B hB hAB
    have hA2 := ((hmemG A).mp (Finset.mem_coe.mp hA)).2
    have hB2 := ((hmemG B).mp (Finset.mem_coe.mp hB)).2
    have hAB' : A \ T = B \ T := hAB
    ext x
    by_cases hx : x ∈ T
    · exact ⟨fun _ => hB2 hx, fun _ => hA2 hx⟩
    · have := Finset.ext_iff.mp hAB' x
      simpa [Finset.mem_sdiff, hx] using this
  obtain ⟨H, hH⟩ : ∃ H, H = G.image (fun A : Finset ℕ => A \ T) := ⟨_, rfl⟩
  have hHcard : H.card = G.card := by
    rw [hH]; exact Finset.card_image_of_injOn hinj
  have hHmem : ∀ B ∈ H, ∃ A, A ∈ F ∧ T ⊆ A ∧ A \ T = B := by
    intro B hB
    rw [hH] at hB
    obtain ⟨A, hA, hAB⟩ := Finset.mem_image.mp hB
    exact ⟨A, ((hmemG A).mp hA).1, ((hmemG A).mp hA).2, hAB⟩
  have hHk : ∀ B ∈ H, B.card = k - T.card := by
    intro B hB
    obtain ⟨A, hAF, hTA, hAB⟩ := hHmem B hB
    rw [← hAB]
    have h1 := wild_card_sdiff hTA
    have h2 := hF A hAF
    omega
  by_contra hlt
  rw [not_le, ← hHcard] at hlt
  obtain ⟨S, hSH, hSr, hS⟩ := hC (k - T.card) H hHk hlt
  obtain ⟨Y, hY⟩ : ∃ Y : Finset ℕ, ∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∩ B = Y := hS
  have hdisj : ∀ B ∈ S, ∀ x ∈ B, x ∉ T := by
    intro B hB x hx hxT
    obtain ⟨A, _, _, hAB⟩ := hHmem B (hSH hB)
    rw [← hAB] at hx
    exact (Finset.mem_sdiff.mp hx).2 hxT
  have hinj2 : Set.InjOn (fun B : Finset ℕ => B ∪ T) (S : Set (Finset ℕ)) := by
    intro B1 h1 B2 h2 h12
    have h12' : B1 ∪ T = B2 ∪ T := h12
    have h1' := Finset.mem_coe.mp h1
    have h2' := Finset.mem_coe.mp h2
    ext x
    constructor
    · intro hx
      have hx' : x ∈ B2 ∪ T := by rw [← h12']; exact Finset.mem_union_left T hx
      rcases Finset.mem_union.mp hx' with h | h
      · exact h
      · exact absurd h (hdisj B1 h1' x hx)
    · intro hx
      have hx' : x ∈ B1 ∪ T := by rw [h12']; exact Finset.mem_union_left T hx
      rcases Finset.mem_union.mp hx' with h | h
      · exact h
      · exact absurd h (hdisj B2 h2' x hx)
  obtain ⟨S', hS'⟩ : ∃ S', S' = S.image (fun B : Finset ℕ => B ∪ T) := ⟨_, rfl⟩
  have hS'F : S' ⊆ F := by
    intro A' hA'
    rw [hS'] at hA'
    obtain ⟨B, hBS, hBA⟩ := Finset.mem_image.mp hA'
    obtain ⟨A, hAF, hTA, hAB⟩ := hHmem B (hSH hBS)
    rw [← hBA]
    show B ∪ T ∈ F
    rw [← hAB, wild_sdiff_union hTA]
    exact hAF
  have hS'card : S'.card = r := by
    rw [hS', Finset.card_image_of_injOn hinj2]; exact hSr
  have hsun : IsSunflowerFamily S' := by
    show ∃ Y : Finset ℕ, ∀ A ∈ S', ∀ B ∈ S', A ≠ B → A ∩ B = Y
    refine ⟨Y ∪ T, ?_⟩
    intro A' hA' B' hB' hne
    rw [hS'] at hA' hB'
    obtain ⟨B1, hB1, h1⟩ := Finset.mem_image.mp hA'
    obtain ⟨B2, hB2, h2⟩ := Finset.mem_image.mp hB'
    subst h1
    subst h2
    have hne' : B1 ≠ B2 := by
      intro h; apply hne; rw [h]
    have hY' := hY B1 hB1 B2 hB2 hne'
    show (B1 ∪ T) ∩ (B2 ∪ T) = Y ∪ T
    rw [← hY']
    ext x
    simp only [Finset.mem_inter, Finset.mem_union]
    tauto
  exact hfree S' hS'F hS'card hsun

theorem wild_choose_mul {n k t : ℕ} (hkn : k ≤ n) (htk : t ≤ k) :
    n.choose k * k.choose t = n.choose t * (n - t).choose (k - t) := by
  first
  | exact Nat.choose_mul hkn htk
  | exact Nat.choose_mul htk
  | exact Nat.choose_mul (n := n) (k := k) (s := t) htk

theorem main : Hypothesis → Result := by
  intro hyp r
  obtain ⟨C0, hC0⟩ := hyp r
  have hC : ∀ k : ℕ, ∀ F : Finset (Finset ℕ),
      (∀ A ∈ F, A.card = k) → (C0 + 1) ^ k < F.card →
        ∃ S : Finset (Finset ℕ), S ⊆ F ∧ S.card = r ∧ IsSunflowerFamily S := by
    intro k F hF hlt
    exact hC0 k F hF (lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.le_succ C0) k) hlt)
  refine ⟨2 * (C0 + 1), by omega, ?_⟩
  intro n k s F hFsub hfree hsk hD
  rcases Finset.eq_empty_or_nonempty F with hE | ⟨A0, hA0⟩
  · subst hE; simp
  have hkn : k ≤ n := by
    have h := Finset.mem_powersetCard.mp (hFsub hA0)
    have := Finset.card_le_card h.1
    rw [h.2, Finset.card_range] at this
    exact this
  have hFk : ∀ A ∈ F, A.card = k := fun A hA => (Finset.mem_powersetCard.mp (hFsub hA)).2
  obtain ⟨t, ht⟩ : ∃ t, t = k - s := ⟨_, rfl⟩
  have hkt : k - t = s := by omega
  have htk : t ≤ k := by omega
  have htn : t ≤ n := by omega
  have hdc : F.card * k.choose t ≤
      (Finset.powersetCard t (Finset.range n)).card * (C0 + 1) ^ s := by
    refine Finset.card_mul_le_card_mul (fun A T : Finset ℕ => T ⊆ A) ?_ ?_
    · intro A hA
      have hA' := Finset.mem_powersetCard.mp (hFsub hA)
      calc k.choose t = (Finset.powersetCard t A).card := by
            rw [Finset.card_powersetCard, hA'.2]
        _ ≤ _ := by
          apply Finset.card_le_card
          intro T hT
          have hT' := Finset.mem_powersetCard.mp hT
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_powersetCard.mpr ⟨hT'.1.trans hA'.1, hT'.2⟩, hT'.1⟩
    · intro T hT
      have hT' := Finset.mem_powersetCard.mp hT
      have h := link_card_le r (C0 + 1) hC F k hFk hfree T
      rw [hT'.2, hkt] at h
      exact h
  have hdc' : F.card * k.choose t ≤ n.choose t * (C0 + 1) ^ s := by
    have := hdc
    rwa [Finset.card_powersetCard, Finset.card_range] at this
  have hid : n.choose k * k.choose t = n.choose t * (n - t).choose s := by
    have := wild_choose_mul hkn htk
    rw [hkt] at this
    exact this
  have h1 : F.card * (n.choose t * (n - t).choose s) ≤
      n.choose k * (n.choose t * (C0 + 1) ^ s) := by
    calc F.card * (n.choose t * (n - t).choose s)
        = n.choose k * (F.card * k.choose t) := by rw [← hid]; ring
      _ ≤ n.choose k * (n.choose t * (C0 + 1) ^ s) := Nat.mul_le_mul le_rfl hdc'
  have h2 : F.card * (n - t).choose s ≤ n.choose k * (C0 + 1) ^ s := by
    have h3 : n.choose t * (F.card * (n - t).choose s) ≤
        n.choose t * (n.choose k * (C0 + 1) ^ s) := by
      calc n.choose t * (F.card * (n - t).choose s)
          = F.card * (n.choose t * (n - t).choose s) := by ring
        _ ≤ n.choose k * (n.choose t * (C0 + 1) ^ s) := h1
        _ = n.choose t * (n.choose k * (C0 + 1) ^ s) := by ring
    exact le_of_mul_le_mul_left h3 (Nat.choose_pos htn)
  have hBs : 2 * (C0 + 1) * s ≤ n - t := le_trans hD (by omega)
  have h3 := pow_le_choose_aux (2 * (C0 + 1)) s (n - t) hBs
  have h4 : F.card * (2 * (C0 + 1)) ^ s ≤ n.choose k * (C0 + 1) ^ s :=
    le_trans (Nat.mul_le_mul le_rfl h3) h2
  have h5 : F.card * 2 ^ s * (C0 + 1) ^ s ≤ n.choose k * (C0 + 1) ^ s := by
    calc F.card * 2 ^ s * (C0 + 1) ^ s = F.card * (2 * (C0 + 1)) ^ s := by
          rw [mul_pow]; ring
      _ ≤ n.choose k * (C0 + 1) ^ s := h4
  exact le_of_mul_le_mul_right h5 (pow_pos (Nat.succ_pos C0) s)
