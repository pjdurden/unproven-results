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
/-- Erdős–Szemerédi type bound: for every `r` there is `M` such that every family of
subsets of `{0, …, n-1}` (of arbitrary sizes) with no `r` distinct members forming a
sunflower has at most `4 · 2^(M n / (M+1))` members, i.e. exponentially fewer than `2^n`. -/
def Result : Prop :=
  ∀ r : ℕ, ∃ M : ℕ, ∀ n : ℕ, ∀ F : Finset (Finset ℕ),
    (∀ A ∈ F, A ⊆ Finset.range n) →
    (∀ S ⊆ F, S.card = r → ¬ IsSunflowerFamily S) →
      F.card ^ (M + 1) ≤ 2 ^ (M * n + 2 * M + 2)

-- @@ Proof
def SFFree (r : ℕ) (G : Finset (Finset ℕ)) : Prop :=
  ∀ S ⊆ G, S.card = r → ¬ IsSunflowerFamily S

lemma free_mono {r : ℕ} {F G : Finset (Finset ℕ)} (hF : SFFree r F) (hGF : G ⊆ F) :
    SFFree r G := by
  unfold SFFree at *
  intro S hS hc hs
  exact hF S (hS.trans hGF) hc hs

lemma unif_bound {r C : ℕ}
    (hC : ∀ k : ℕ, ∀ F : Finset (Finset ℕ),
      (∀ A ∈ F, A.card = k) → C ^ k < F.card →
        ∃ S : Finset (Finset ℕ), S ⊆ F ∧ S.card = r ∧ IsSunflowerFamily S)
    {k : ℕ} {G : Finset (Finset ℕ)} (hfree : SFFree r G) (hG : ∀ A ∈ G, A.card = k) :
    G.card ≤ (C + 1) ^ k := by
  by_contra hlt
  have hlt' : (C + 1) ^ k < G.card := not_le.mp hlt
  have h : C ^ k < G.card := lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.le_succ C) k) hlt'
  obtain ⟨S, hS, hcard, hsun⟩ := hC k G hG h
  exact hfree S hS hcard hsun

lemma link_free {r : ℕ} {F : Finset (Finset ℕ)} (hF : SFFree r F) (T : Finset ℕ)
    {G : Finset (Finset ℕ)} (hG : ∀ B ∈ G, Disjoint B T ∧ B ∪ T ∈ F) : SFFree r G := by
  unfold SFFree at *
  intro S hS hcard hsun
  have key : ∀ B : Finset ℕ, Disjoint B T → (B ∪ T) \ T = B := by
    intro B hB
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨h | h, h'⟩
      · exact h
      · exact absurd h h'
    · intro h
      exact ⟨Or.inl h, Finset.disjoint_left.mp hB h⟩
  have hinj : Set.InjOn (fun B : Finset ℕ => B ∪ T) (S : Set (Finset ℕ)) := by
    intro B1 h1 B2 h2 heq
    have d1 := (hG B1 (hS h1)).1
    have d2 := (hG B2 (hS h2)).1
    have heq' : B1 ∪ T = B2 ∪ T := heq
    calc B1 = (B1 ∪ T) \ T := (key B1 d1).symm
      _ = (B2 ∪ T) \ T := by rw [heq']
      _ = B2 := key B2 d2
  have h1 : S.image (fun B : Finset ℕ => B ∪ T) ⊆ F := by
    intro A hA
    rw [Finset.mem_image] at hA
    obtain ⟨B, hB, rfl⟩ := hA
    exact (hG B (hS hB)).2
  have h2 : (S.image (fun B : Finset ℕ => B ∪ T)).card = r := by
    rw [Finset.card_image_of_injOn hinj, hcard]
  have h3 : IsSunflowerFamily (S.image (fun B : Finset ℕ => B ∪ T)) := by
    obtain ⟨Y, hY⟩ := hsun
    refine ⟨Y ∪ T, ?_⟩
    intro A1 hA1 A2 hA2 hne
    rw [Finset.mem_image] at hA1 hA2
    obtain ⟨B1, hB1, rfl⟩ := hA1
    obtain ⟨B2, hB2, rfl⟩ := hA2
    have hne' : B1 ≠ B2 := by
      intro h
      apply hne
      rw [h]
    rw [← hY B1 hB1 B2 hB2 hne']
    ext x
    simp only [Finset.mem_inter, Finset.mem_union]
    tauto
  exact hF _ h1 h2 h3

lemma geom_le (C m : ℕ) (hC : 1 ≤ C) : ∑ i ∈ Finset.range m, C ^ i ≤ (C + 1) ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have h1 : C ^ k ≤ (C + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ C) k
    have h2 : C ^ k ≤ (C + 1) ^ k * C :=
      calc C ^ k ≤ (C + 1) ^ k := h1
        _ = (C + 1) ^ k * 1 := (mul_one _).symm
        _ ≤ (C + 1) ^ k * C := Nat.mul_le_mul_left _ hC
    calc ∑ i ∈ Finset.range k, C ^ i + C ^ k ≤ (C + 1) ^ k + (C + 1) ^ k * C :=
          Nat.add_le_add ih h2
      _ = (C + 1) ^ k * (C + 1) := by ring

lemma succ_mul_choose' : ∀ t j : ℕ,
    (t + 1) * t.choose j = (t + 1).choose (j + 1) * (j + 1) := by
  intro t
  induction t with
  | zero =>
    intro j
    cases j with
    | zero => simp
    | succ i =>
      rw [Nat.choose_succ_succ]
      simp
  | succ t ih =>
    intro j
    cases j with
    | zero => simp
    | succ i =>
      have h1 := ih i
      have h2 := ih (i + 1)
      have hc : (t + 1).choose (i + 1) = t.choose i + t.choose (i + 1) :=
        Nat.choose_succ_succ t i
      have hd : (t + 1 + 1).choose (i + 1 + 1)
          = (t + 1).choose (i + 1) + (t + 1).choose (i + 1 + 1) :=
        Nat.choose_succ_succ (t + 1) (i + 1)
      rw [hd]
      have hc' : (t + 1) * (t + 1).choose (i + 1)
          = (t + 1) * t.choose i + (t + 1) * t.choose (i + 1) := by
        rw [hc]; ring
      nlinarith [h1, h2, hc', hc]

lemma pow_le_choose_mul (q j : ℕ) : q ^ j ≤ (q * j).choose j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rcases Nat.eq_zero_or_pos q with hq | hq
    · subst hq
      simp
    · have hpos : 0 < q * (j + 1) := Nat.mul_pos hq (Nat.succ_pos j)
      obtain ⟨t, ht⟩ : ∃ t, q * (j + 1) = t + 1 := ⟨q * (j + 1) - 1, by omega⟩
      have hexp : q * (j + 1) = q * j + q := by ring
      have htj : q * j ≤ t := by omega
      have hmono : (q * j).choose j ≤ t.choose j := Nat.choose_le_choose j htj
      have hs : (t + 1) * t.choose j = (t + 1).choose (j + 1) * (j + 1) :=
        succ_mul_choose' t j
      rw [ht]
      have hmul : q ^ (j + 1) * (j + 1) ≤ (t + 1).choose (j + 1) * (j + 1) :=
        calc q ^ (j + 1) * (j + 1) = (q * (j + 1)) * q ^ j := by ring
          _ = (t + 1) * q ^ j := by rw [ht]
          _ ≤ (t + 1) * t.choose j := Nat.mul_le_mul_left _ (ih.trans hmono)
          _ = (t + 1).choose (j + 1) * (j + 1) := hs
      exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos j)

lemma lt_two_pow' (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih => rw [pow_succ]; omega

lemma core (r C : ℕ)
    (hC : ∀ k : ℕ, ∀ F : Finset (Finset ℕ),
      (∀ A ∈ F, A.card = k) → C ^ k < F.card →
        ∃ S : Finset (Finset ℕ), S ⊆ F ∧ S.card = r ∧ IsSunflowerFamily S)
    (n : ℕ) (F : Finset (Finset ℕ)) (hsub : ∀ A ∈ F, A ⊆ Finset.range n)
    (hfree : SFFree r F) (E M j m : ℕ) (hE : E = C + 2) (hM : M = 2 * E * E)
    (hj : j = n / (M + 1)) (hm : m = 2 * E * j) :
    F.card ^ (M + 1) ≤ 2 ^ (M * n + 2 * M + 2) := by
  have hEpos : 0 < E := by omega
  obtain ⟨Fb, hFb⟩ : ∃ G : Finset (Finset ℕ), G = F.filter (fun A => m ≤ A.card) := ⟨_, rfl⟩
  obtain ⟨Fs, hFs⟩ : ∃ G : Finset (Finset ℕ), G = F.filter (fun A => ¬ m ≤ A.card) :=
    ⟨_, rfl⟩
  have hsplit : F.card ≤ Fb.card + Fs.card := by
    have hcov : F ⊆ Fb ∪ Fs := by
      intro A hA
      rw [Finset.mem_union, hFb, hFs, Finset.mem_filter, Finset.mem_filter]
      by_cases h : m ≤ A.card
      · exact Or.inl ⟨hA, h⟩
      · exact Or.inr ⟨hA, h⟩
    calc F.card ≤ (Fb ∪ Fs).card := Finset.card_le_card hcov
      _ ≤ Fb.card + Fs.card := Finset.card_union_le _ _
  -- Step 3: small sets
  have hsmall : Fs.card ≤ E ^ m := by
    have hcov : Fs ⊆ (Finset.range m).biUnion (fun i => Fs.filter (fun A => A.card = i)) := by
      intro A hA
      rw [Finset.mem_biUnion]
      refine ⟨A.card, ?_, ?_⟩
      · rw [Finset.mem_range]
        have h := hA
        rw [hFs, Finset.mem_filter] at h
        have h2 := h.2
        omega
      · rw [Finset.mem_filter]
        exact ⟨hA, rfl⟩
    have hlayer : ∀ i ∈ Finset.range m,
        (Fs.filter (fun A => A.card = i)).card ≤ (C + 1) ^ i := by
      intro i _
      apply unif_bound hC
      · apply free_mono hfree
        intro A hA
        rw [Finset.mem_filter] at hA
        have h := hA.1
        rw [hFs, Finset.mem_filter] at h
        exact h.1
      · intro A hA
        exact (Finset.mem_filter.mp hA).2
    have hgeom := geom_le (C + 1) m (by omega)
    have hE2 : C + 1 + 1 = E := by omega
    rw [hE2] at hgeom
    calc Fs.card ≤ ((Finset.range m).biUnion (fun i => Fs.filter (fun A => A.card = i))).card :=
          Finset.card_le_card hcov
      _ ≤ ∑ i ∈ Finset.range m, (Fs.filter (fun A => A.card = i)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ i ∈ Finset.range m, (C + 1) ^ i := Finset.sum_le_sum hlayer
      _ ≤ E ^ m := hgeom
  have hsmall2 : Fs.card * 2 ^ j ≤ 2 ^ n := by
    have h1 : E ^ m ≤ 2 ^ (E * m) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (le_of_lt (lt_two_pow' E)) m
    have h3 : j * (M + 1) ≤ n := by
      rw [hj]
      exact Nat.div_mul_le_self n (M + 1)
    have h4 : E * m + j = j * (M + 1) := by
      rw [hm, hM]
      ring
    have h2 : E * m + j ≤ n := by
      rw [h4]
      exact h3
    calc Fs.card * 2 ^ j ≤ E ^ m * 2 ^ j := Nat.mul_le_mul_right _ hsmall
      _ ≤ 2 ^ (E * m) * 2 ^ j := Nat.mul_le_mul_right _ h1
      _ = 2 ^ (E * m + j) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) h2
  -- Step 4: large sets, double counting
  have hbig : Fb.card * 2 ^ j ≤ 2 ^ n := by
    obtain ⟨P, hP⟩ : ∃ P : Finset (Σ _ : Finset ℕ, Finset ℕ),
        P = Fb.sigma (fun A => A.powersetCard j) := ⟨_, rfl⟩
    have hPmem : ∀ p ∈ P, p.2 ⊆ p.1 ∧ p.2.card = j ∧ p.1 ∈ F := by
      intro p hp
      rw [hP, Finset.mem_sigma, Finset.mem_powersetCard] at hp
      have h := hp.1
      rw [hFb, Finset.mem_filter] at h
      exact ⟨hp.2.1, hp.2.2, h.1⟩
    have hPlow : Fb.card * (2 * E) ^ j ≤ P.card := by
      rw [hP, Finset.card_sigma]
      calc Fb.card * (2 * E) ^ j = ∑ A ∈ Fb, (2 * E) ^ j := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ A ∈ Fb, (A.powersetCard j).card := by
          apply Finset.sum_le_sum
          intro A hA
          rw [Finset.card_powersetCard]
          have hA' := hA
          rw [hFb, Finset.mem_filter] at hA'
          calc (2 * E) ^ j ≤ ((2 * E) * j).choose j := pow_le_choose_mul _ _
            _ = m.choose j := by rw [hm]
            _ ≤ A.card.choose j := Nat.choose_le_choose j hA'.2
    have hfib : ∀ T ∈ P.image (fun p : (Σ _ : Finset ℕ, Finset ℕ) => p.1 \ p.2),
        (P.filter (fun p : (Σ _ : Finset ℕ, Finset ℕ) => p.1 \ p.2 = T)).card
          ≤ (C + 1) ^ j := by
      intro T _
      have hQmem : ∀ p ∈ P.filter (fun p : (Σ _ : Finset ℕ, Finset ℕ) => p.1 \ p.2 = T),
          p.2 ⊆ p.1 ∧ p.2.card = j ∧ p.1 ∈ F ∧ p.1 \ p.2 = T := by
        intro p hp
        rw [Finset.mem_filter] at hp
        obtain ⟨h1, h2, h3⟩ := hPmem p hp.1
        exact ⟨h1, h2, h3, hp.2⟩
      have hinj : Set.InjOn (fun p : (Σ _ : Finset ℕ, Finset ℕ) => p.2)
          ((P.filter (fun p : (Σ _ : Finset ℕ, Finset ℕ) => p.1 \ p.2 = T) :
            Finset (Σ _ : Finset ℕ, Finset ℕ)) : Set (Σ _ : Finset ℕ, Finset ℕ)) := by
        intro p hp p' hp' heq
        obtain ⟨h1, -, -, h4⟩ := hQmem p hp
        obtain ⟨h1', -, -, h4'⟩ := hQmem p' hp'
        have heq' : p.2 = p'.2 := heq
        have e : p.1 = p'.1 :=
          calc p.1 = p.2 ∪ (p.1 \ p.2) := (Finset.union_sdiff_of_subset h1).symm
            _ = p'.2 ∪ (p'.1 \ p'.2) := by rw [h4, h4', heq']
            _ = p'.1 := Finset.union_sdiff_of_subset h1'
        exact Sigma.ext e (heq_of_eq heq')
      rw [← Finset.card_image_of_injOn hinj]
      apply unif_bound hC
      · apply link_free hfree T
        intro B hB
        rw [Finset.mem_image] at hB
        obtain ⟨p, hp, rfl⟩ := hB
        obtain ⟨h1, -, h3, h4⟩ := hQmem p hp
        refine ⟨?_, ?_⟩
        · show Disjoint p.2 T
          rw [← h4]
          exact Finset.disjoint_sdiff
        · show p.2 ∪ T ∈ F
          rw [← h4, Finset.union_sdiff_of_subset h1]
          exact h3
      · intro B hB
        rw [Finset.mem_image] at hB
        obtain ⟨p, hp, rfl⟩ := hB
        exact (hQmem p hp).2.1
    have hPup : P.card ≤ (C + 1) ^ j * 2 ^ n := by
      have h1 := Finset.card_le_mul_card_image
        (f := fun p : (Σ _ : Finset ℕ, Finset ℕ) => p.1 \ p.2) P ((C + 1) ^ j) hfib
      have hsub' : P.image (fun p : (Σ _ : Finset ℕ, Finset ℕ) => p.1 \ p.2)
          ⊆ (Finset.range n).powerset := by
        intro T hT
        rw [Finset.mem_image] at hT
        obtain ⟨p, hp, rfl⟩ := hT
        rw [Finset.mem_powerset]
        have hpF := (hPmem p hp).2.2
        intro x hx
        exact hsub _ hpF (Finset.mem_sdiff.mp hx).1
      have h2 : (P.image (fun p : (Σ _ : Finset ℕ, Finset ℕ) => p.1 \ p.2)).card ≤ 2 ^ n := by
        calc _ ≤ ((Finset.range n).powerset).card := Finset.card_le_card hsub'
          _ = 2 ^ n := by rw [Finset.card_powerset, Finset.card_range]
      calc P.card ≤ (C + 1) ^ j *
            (P.image (fun p : (Σ _ : Finset ℕ, Finset ℕ) => p.1 \ p.2)).card := h1
        _ ≤ (C + 1) ^ j * 2 ^ n := Nat.mul_le_mul_left _ h2
    have hEj : (C + 1) ^ j ≤ E ^ j := Nat.pow_le_pow_left (by omega) j
    have hpos : 0 < E ^ j := pow_pos hEpos j
    have key : (Fb.card * 2 ^ j) * E ^ j ≤ 2 ^ n * E ^ j := by
      calc (Fb.card * 2 ^ j) * E ^ j = Fb.card * (2 * E) ^ j := by
            rw [mul_pow]
            ring
        _ ≤ P.card := hPlow
        _ ≤ (C + 1) ^ j * 2 ^ n := hPup
        _ ≤ E ^ j * 2 ^ n := Nat.mul_le_mul_right _ hEj
        _ = 2 ^ n * E ^ j := by ring
    exact Nat.le_of_mul_le_mul_right key hpos
  -- Step 5: combine
  have hF2 : F.card * 2 ^ j ≤ 2 ^ (n + 1) := by
    calc F.card * 2 ^ j ≤ (Fb.card + Fs.card) * 2 ^ j := Nat.mul_le_mul_right _ hsplit
      _ = Fb.card * 2 ^ j + Fs.card * 2 ^ j := by ring
      _ ≤ 2 ^ n + 2 ^ n := Nat.add_le_add hbig hsmall2
      _ = 2 ^ (n + 1) := by ring
  have hnj : n ≤ (M + 1) * j + M := by
    have h1 := Nat.div_add_mod n (M + 1)
    have h2 := Nat.mod_lt n (show 0 < M + 1 from Nat.succ_pos M)
    rw [← hj] at h1
    have h3 : n % (M + 1) ≤ M := Nat.le_of_lt_succ h2
    calc n = (M + 1) * j + n % (M + 1) := h1.symm
      _ ≤ (M + 1) * j + M := Nat.add_le_add_left h3 _
  have hpow : (F.card * 2 ^ j) ^ (M + 1) ≤ (2 ^ (n + 1)) ^ (M + 1) :=
    Nat.pow_le_pow_left hF2 _
  rw [mul_pow, ← pow_mul, ← pow_mul] at hpow
  have hexp : (n + 1) * (M + 1) ≤ j * (M + 1) + (M * n + 2 * M + 2) := by
    nlinarith [hnj]
  have hpos : 0 < 2 ^ (j * (M + 1)) := by positivity
  have hfin : F.card ^ (M + 1) * 2 ^ (j * (M + 1))
      ≤ 2 ^ (M * n + 2 * M + 2) * 2 ^ (j * (M + 1)) := by
    calc F.card ^ (M + 1) * 2 ^ (j * (M + 1)) ≤ 2 ^ ((n + 1) * (M + 1)) := hpow
      _ ≤ 2 ^ (j * (M + 1) + (M * n + 2 * M + 2)) := Nat.pow_le_pow_right (by norm_num) hexp
      _ = 2 ^ (M * n + 2 * M + 2) * 2 ^ (j * (M + 1)) :=
          (pow_add 2 (j * (M + 1)) (M * n + 2 * M + 2)).trans (Nat.mul_comm _ _)
  exact Nat.le_of_mul_le_mul_right hfin hpos

theorem main : Hypothesis → Result := by
  intro hH r
  obtain ⟨C, hC⟩ := hH r
  refine ⟨2 * (C + 2) * (C + 2), ?_⟩
  intro n F hsub hfree0
  have hfree : SFFree r F := hfree0
  exact core r C hC n F hsub hfree (C + 2) (2 * (C + 2) * (C + 2)) (n / (2 * (C + 2) * (C + 2) + 1))
    (2 * (C + 2) * (n / (2 * (C + 2) * (C + 2) + 1))) rfl rfl rfl rfl
