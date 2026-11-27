-- @@ Hyp
/-- Prime power conjecture: every finite projective plane has prime power order. -/
def Hypothesis : Prop :=
  ∀ (P L : Type) [Membership P L] [Finite P] [Finite L]
    [Configuration.ProjectivePlane P L],
    IsPrimePow (Configuration.ProjectivePlane.order P L)

-- @@ Stmt
/-- Any two words of the code that agree in two different positions are equal,
so distinct words have Hamming distance at least `n`. -/
def TwoDetermined (n : ℕ) (C : Finset (Fin (n+1) → Fin n)) : Prop :=
  ∀ u ∈ C, ∀ v ∈ C, ∀ i j : Fin (n+1), i ≠ j → u i = v i → u j = v j → u = v

/-- If `n` is not a prime power, a code of length `n+1` over `n` symbols in which
distinct words agree at most once has at most `n^2 - 2` words. -/
def Result : Prop :=
  ∀ n : ℕ, 2 ≤ n → ¬ IsPrimePow n →
    ∀ C : Finset (Fin (n+1) → Fin n), TwoDetermined n C → C.card + 2 ≤ n ^ 2

-- @@ Proof
abbrev Pt {n : ℕ} (C : Finset (Fin (n+1) → Fin n)) : Type :=
  {u : Fin (n+1) → Fin n // u ∈ C} ⊕ Fin (n+1)

abbrev Ln (n : ℕ) : Type := (Fin (n+1) × Fin n) ⊕ Unit

def inc {n : ℕ} {C : Finset (Fin (n+1) → Fin n)} : Pt C → Ln n → Prop
  | Sum.inl u, Sum.inl ia => u.1 ia.1 = ia.2
  | Sum.inl _, Sum.inr _ => False
  | Sum.inr j, Sum.inl ia => j = ia.1
  | Sum.inr _, Sum.inr _ => True

@[reducible] def memI {n : ℕ} (C : Finset (Fin (n+1) → Fin n)) :
    Membership (Pt C) (Ln n) := ⟨fun l p => inc p l⟩

theorem three_pos {n : ℕ} (hn : 2 ≤ n) :
    ∃ i j k : Fin (n+1), i ≠ j ∧ i ≠ k ∧ j ≠ k :=
  ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩,
    fun h => (show ¬ ((0:ℕ) = 1) by decide) (congrArg Fin.val h),
    fun h => (show ¬ ((0:ℕ) = 2) by decide) (congrArg Fin.val h),
    fun h => (show ¬ ((1:ℕ) = 2) by decide) (congrArg Fin.val h)⟩

theorem pair_inj {n : ℕ} {C : Finset (Fin (n+1) → Fin n)} (hC : TwoDetermined n C)
    {i j : Fin (n+1)} (hij : i ≠ j) :
    (C.image (fun u => (u i, u j))).card = C.card := by
  apply Finset.card_image_of_injOn
  intro u hu v hv h
  exact hC u (Finset.mem_coe.1 hu) v (Finset.mem_coe.1 hv) i j hij
    (congrArg Prod.fst h) (congrArg Prod.snd h)

theorem inc_eq {n : ℕ} {C : Finset (Fin (n+1) → Fin n)} (hC : TwoDetermined n C) :
    ∀ (p q : Pt C) (l m : Ln n), inc p l → inc q l → inc p m → inc q m →
      p = q ∨ l = m := by
  rintro (u | j) (v | k) (⟨i, a⟩ | x) (⟨i', b⟩ | y) h1 h2 h3 h4 <;>
  first
  | exact False.elim h1
  | exact False.elim h2
  | exact False.elim h3
  | exact False.elim h4
  | exact Or.inr rfl
  | exact Or.inl (congrArg Sum.inr
      ((show j = i from h1).trans (show k = i from h2).symm))
  | exact Or.inl (congrArg Sum.inr
      ((show j = i' from h3).trans (show k = i' from h4).symm))
  | (have e1 : u.1 i = a := h1
     have e2 : v.1 i = a := h2
     have e3 : u.1 i' = b := h3
     have e4 : v.1 i' = b := h4
     by_cases hij : i = i'
     · right
       subst hij
       have hab : a = b := e1.symm.trans e3
       rw [hab]
     · left
       exact congrArg Sum.inl (Subtype.ext (hC _ u.2 _ v.2 i i' hij
         (e1.trans e2.symm) (e3.trans e4.symm))))
  | (have e1 : u.1 i = a := h1
     have e2 : k = i := h2
     have e3 : u.1 i' = b := h3
     have e4 : k = i' := h4
     right
     rw [← e1, ← e3, ← e2, ← e4])
  | (have e1 : v.1 i = a := h2
     have e2 : j = i := h1
     have e3 : v.1 i' = b := h4
     have e4 : j = i' := h3
     right
     rw [← e1, ← e3, ← e2, ← e4])

theorem full_prime (H : Hypothesis) {n : ℕ} (hn : 2 ≤ n)
    (C : Finset (Fin (n+1) → Fin n)) (hC : TwoDetermined n C)
    (hcard : C.card = n ^ 2) : IsPrimePow n := by
  have surj : ∀ i j : Fin (n+1), i ≠ j → ∀ a b : Fin n,
      ∃ u ∈ C, u i = a ∧ u j = b := by
    intro i j hij a b
    have himg : C.image (fun u => (u i, u j)) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [pair_inj hC hij, hcard]
      simp [pow_two]
    have hm : (a, b) ∈ C.image (fun u => (u i, u j)) := by
      rw [himg]; exact Finset.mem_univ _
    obtain ⟨u, hu, h⟩ := Finset.mem_image.1 hm
    exact ⟨u, hu, congrArg Prod.fst h, congrArg Prod.snd h⟩
  haveI nt1 : Nontrivial (Fin (n+1)) := Fin.nontrivial_iff_two_le.2 (by omega)
  haveI nt2 : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  let z : Fin n := ⟨0, by omega⟩
  obtain ⟨i, j, k, hij, hik, hjk⟩ := three_pos hn
  obtain ⟨w, hw, -, -⟩ := surj i j hij z z
  have meet : ∀ l m : Ln n, l ≠ m → ∃ p : Pt C, inc p l ∧ inc p m := by
    rintro (⟨s, a⟩ | x) (⟨t, b⟩ | y) h
    · by_cases hst : s = t
      · exact ⟨Sum.inr s, show s = s from rfl, show s = t from hst⟩
      · obtain ⟨u, hu, e1, e2⟩ := surj s t hst a b
        exact ⟨Sum.inl ⟨u, hu⟩, show u s = a from e1, show u t = b from e2⟩
    · exact ⟨Sum.inr s, show s = s from rfl, trivial⟩
    · exact ⟨Sum.inr t, trivial, show t = t from rfl⟩
    · exact (h rfl).elim
  have expt : ∀ l : Ln n, ∃ p : Pt C, ¬ inc p l := by
    rintro (⟨s, a⟩ | x)
    · obtain ⟨t, ht⟩ := exists_ne s
      exact ⟨Sum.inr t, fun h => ht h⟩
    · exact ⟨Sum.inl ⟨w, hw⟩, fun h => h⟩
  have exln : ∀ p : Pt C, ∃ l : Ln n, ¬ inc p l := by
    rintro (u | s)
    · exact ⟨Sum.inr (), fun h => h⟩
    · obtain ⟨t, ht⟩ := exists_ne s
      exact ⟨Sum.inl (t, z), fun h => ht (Eq.symm h)⟩
  have cfg : ∃ (p₁ p₂ p₃ : Pt C) (l₁ l₂ l₃ : Ln n),
      ¬ inc p₁ l₂ ∧ ¬ inc p₁ l₃ ∧ ¬ inc p₂ l₁ ∧ inc p₂ l₂ ∧ inc p₂ l₃ ∧
      ¬ inc p₃ l₁ ∧ inc p₃ l₂ ∧ ¬ inc p₃ l₃ := by
    obtain ⟨a, ha⟩ := exists_ne (w i)
    refine ⟨Sum.inl ⟨w, hw⟩, Sum.inr i, Sum.inr j,
      Sum.inl (k, z), Sum.inr (), Sum.inl (i, a), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun h => h
    · exact fun h => ha (Eq.symm h)
    · exact fun h => hik h
    · exact trivial
    · exact (show i = i from rfl)
    · exact fun h => hjk h
    · exact trivial
    · exact fun h => hij (Eq.symm h)
  have hP : Fintype.card (Pt C) = n ^ 2 + (n + 1) := by
    simp only [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin, hcard]
  have hL : Fintype.card (Ln n) = (n + 1) * n + 1 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  have hPL : Fintype.card (Pt C) = Fintype.card (Ln n) := by
    rw [hP, hL]; ring
  letI iM : Membership (Pt C) (Ln n) := memI C
  letI hp : Configuration.HasPoints (Pt C) (Ln n) :=
    { exists_point := expt
      exists_line := exln
      eq_or_eq := by
        intro p q l m h1 h2 h3 h4
        exact inc_eq hC p q l m h1 h2 h3 h4
      mkPoint := by
        intro l m h
        exact (meet l m h).choose
      mkPoint_ax := by
        intro l m h
        exact (meet l m h).choose_spec }
  letI hl : Configuration.HasLines (Pt C) (Ln n) :=
    Configuration.HasPoints.hasLines hPL
  letI hpp : Configuration.ProjectivePlane (Pt C) (Ln n) :=
    { hp, hl with exists_config := cfg }
  have hres : IsPrimePow (Configuration.ProjectivePlane.order (Pt C) (Ln n)) :=
    H (Pt C) (Ln n)
  have hord : Fintype.card (Pt C) =
      Configuration.ProjectivePlane.order (Pt C) (Ln n) ^ 2 +
      Configuration.ProjectivePlane.order (Pt C) (Ln n) + 1 :=
    Configuration.ProjectivePlane.card_points _ _
  rw [hP] at hord
  generalize Configuration.ProjectivePlane.order (Pt C) (Ln n) = o at hres hord
  have key : o = n := by
    rcases lt_trichotomy o n with h | h | h
    · nlinarith [Nat.mul_le_mul h.le h.le]
    · exact h
    · nlinarith [Nat.mul_le_mul h.le h.le]
  rw [key] at hres
  exact hres

theorem extend_code {n : ℕ} (hn : 2 ≤ n)
    (C : Finset (Fin (n+1) → Fin n)) (hC : TwoDetermined n C)
    (hcard : C.card + 1 = n * n) :
    ∃ D : Finset (Fin (n+1) → Fin n), TwoDetermined n D ∧ D.card = n * n := by
  have h4 : 4 ≤ n * n := by nlinarith
  have h_a : ∀ i : Fin (n+1), ∃ a : Fin n,
      (C.filter (fun u => u i = a)).card < n := by
    intro i
    by_contra h
    have h' : ∀ a : Fin n, n ≤ (C.filter (fun u => u i = a)).card := by
      intro a
      by_contra hb
      exact h ⟨a, not_le.1 hb⟩
    have hs : C.card = ∑ a : Fin n, (C.filter (fun u => u i = a)).card :=
      Finset.card_eq_sum_card_fiberwise (f := fun u : Fin (n+1) → Fin n => u i)
        (t := Finset.univ) (fun _ _ => by simp)
    have hsum : ∑ _a : Fin n, n ≤ ∑ a : Fin n, (C.filter (fun u => u i = a)).card :=
      Finset.sum_le_sum (fun a _ => h' a)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← hs] at hsum
    linarith
  choose a ha using h_a
  have row : ∀ i j : Fin (n+1), i ≠ j →
      ∃ b : Fin n, ∀ u ∈ C, ¬ (u i = a i ∧ u j = b) := by
    intro i j hij
    by_contra h
    have h' : ∀ b : Fin n, ∃ u, u ∈ C ∧ u i = a i ∧ u j = b := by
      intro b
      by_contra hb
      exact h ⟨b, fun u hu hh => hb ⟨u, hu, hh⟩⟩
    choose g hgC hgi hgj using h'
    have hginj : Function.Injective g := fun b c e =>
      (hgj b).symm.trans ((congrFun e j).trans (hgj c))
    have hsub : Finset.univ.image g ⊆ C.filter (fun u => u i = a i) := by
      intro u hu
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 hu
      exact Finset.mem_filter.2 ⟨hgC b, hgi b⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin] at hc
    exact absurd (ha i) (not_lt.2 hc)
  have miss : ∀ i j : Fin (n+1), i ≠ j → ∀ u ∈ C, ¬ (u i = a i ∧ u j = a j) := by
    intro i j hij
    obtain ⟨b, hb⟩ := row i j hij
    obtain ⟨c, hc⟩ := row j i hij.symm
    have h1 : (a i, b) ∉ C.image (fun u => (u i, u j)) := by
      intro hm
      obtain ⟨u, hu, e⟩ := Finset.mem_image.1 hm
      exact hb u hu ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
    have h2 : (c, a j) ∉ C.image (fun u => (u i, u j)) := by
      intro hm
      obtain ⟨u, hu, e⟩ := Finset.mem_image.1 hm
      exact hc u hu ⟨congrArg Prod.snd e, congrArg Prod.fst e⟩
    have hpq : (a i, b) = (c, a j) := by
      by_contra hne
      have hsub : C.image (fun u => (u i, u j)) ⊆
          ((Finset.univ : Finset (Fin n × Fin n)).erase (a i, b)).erase (c, a j) := by
        intro x hx
        refine Finset.mem_erase.2 ⟨?_, Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩⟩
        · intro e
          rw [e] at hx
          exact h2 hx
        · intro e
          rw [e] at hx
          exact h1 hx
      have hq : (c, a j) ∈ (Finset.univ : Finset (Fin n × Fin n)).erase (a i, b) :=
        Finset.mem_erase.2 ⟨fun e => hne e.symm, Finset.mem_univ _⟩
      have hcl := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hq, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_prod, Fintype.card_fin, pair_inj hC hij] at hcl
      generalize n * n = N at hcl hcard h4
      omega
    have hbj : b = a j := congrArg Prod.snd hpq
    intro u hu hh
    exact hb u hu ⟨hh.1, hh.2.trans hbj.symm⟩
  have haC : a ∉ C := by
    intro h
    obtain ⟨i, j, _, hij, _, _⟩ := three_pos hn
    exact miss i j hij a h ⟨rfl, rfl⟩
  refine ⟨insert a C, ?_, ?_⟩
  · intro u hu v hv i j hij e1 e2
    rcases Finset.mem_insert.1 hu with hu' | hu'
    · rcases Finset.mem_insert.1 hv with hv' | hv'
      · exact hu'.trans hv'.symm
      · exact (miss i j hij v hv' ⟨e1.symm.trans (congrFun hu' i),
          e2.symm.trans (congrFun hu' j)⟩).elim
    · rcases Finset.mem_insert.1 hv with hv' | hv'
      · exact (miss i j hij u hu' ⟨e1.trans (congrFun hv' i),
          e2.trans (congrFun hv' j)⟩).elim
      · exact hC u hu' v hv' i j hij e1 e2
  · have hi : (insert a C).card = C.card + 1 := by
      first
      | exact Finset.card_insert_of_notMem haC
      | simp [haC]
    rw [hi, hcard]

theorem main : Hypothesis → Result := by
  intro H n hn hnp C hC
  by_contra hlt
  obtain ⟨i, j, _, hij, _, _⟩ := three_pos hn
  have hle : C.card ≤ n * n := by
    have h := Finset.card_le_univ (C.image (fun u => (u i, u j)))
    rw [pair_inj hC hij, Fintype.card_prod, Fintype.card_fin] at h
    exact h
  rw [pow_two] at hlt
  have hcases : C.card = n * n ∨ C.card + 1 = n * n := by
    generalize n * n = N at hlt hle ⊢
    omega
  rcases hcases with h | h
  · exact hnp (full_prime H hn C hC (by rw [h, pow_two]))
  · obtain ⟨D, hD, hDc⟩ := extend_code hn C hC h
    exact hnp (full_prime H hn D hD (by rw [hDc, pow_two]))

theorem coord_map (P L : Type) [Membership P L] [Finite P] [Finite L]
    [Configuration.ProjectivePlane P L] (n : ℕ) (hn : 2 ≤ n)
    (ho : Configuration.ProjectivePlane.order P L = n) (l : L) (p : P) (hl : p ∈ l) :
    ∃ φ : L → Fin n, ∀ m m' : L, p ∈ m → p ∈ m' → m ≠ l → m' ≠ l →
      φ m = φ m' → m = m' := by
  classical
  have hg0 : Nat.card {m : L // p ∈ m} =
      Configuration.ProjectivePlane.order P L + 1 := by
    first
    | exact Configuration.ProjectivePlane.lineCount_eq L p
    | exact Configuration.ProjectivePlane.lineCount_eq p
    | exact Configuration.ProjectivePlane.lineCount_eq P L p
  have hg1 : Nat.card {m : L // p ∈ m} = n + 1 := by rw [hg0, ho]
  let g : {m : L // p ∈ m} ≃ Fin (n+1) := Finite.equivFinOfCardEq hg1
  have hz : ∀ m : L, ∃ z : Fin n, ∀ hm : p ∈ m, m ≠ l →
      (g ⟨l, hl⟩).succAbove z = g ⟨m, hm⟩ := by
    intro m
    by_cases h : ∃ _ : p ∈ m, m ≠ l
    · obtain ⟨hm, hne⟩ := h
      have hgne : g ⟨m, hm⟩ ≠ g ⟨l, hl⟩ := fun e =>
        hne (congrArg Subtype.val (g.injective e))
      obtain ⟨z, hz⟩ := Fin.exists_succAbove_eq hgne
      exact ⟨z, fun _ _ => hz⟩
    · exact ⟨⟨0, by omega⟩, fun hm hne => (h ⟨hm, hne⟩).elim⟩
  choose φ hφ using hz
  refine ⟨φ, fun m m' hm hm' hne hne' e => ?_⟩
  have h3 : g ⟨m, hm⟩ = g ⟨m', hm'⟩ :=
    (hφ m hm hne).symm.trans
      ((congrArg (Fin.succAbove (g ⟨l, hl⟩)) e).trans (hφ m' hm' hne'))
  exact congrArg Subtype.val (g.injective h3)

theorem reverse : Result → Hypothesis := by
  intro R P L iM iP iL iPP
  classical
  obtain ⟨n, ho⟩ : ∃ n, Configuration.ProjectivePlane.order P L = n := ⟨_, rfl⟩
  have hn : 2 ≤ n := by
    have h1 : 1 < Configuration.ProjectivePlane.order P L :=
      Configuration.ProjectivePlane.one_lt_order _ _
    omega
  rw [ho]
  by_contra hnp
  obtain ⟨_, _, _, l, _⟩ :=
    Configuration.ProjectivePlane.exists_config (P := P) (L := L)
  have hpc0 : Nat.card {q : P // q ∈ l} =
      Configuration.ProjectivePlane.order P L + 1 := by
    first
    | exact Configuration.ProjectivePlane.pointCount_eq P l
    | exact Configuration.ProjectivePlane.pointCount_eq l
    | exact Configuration.ProjectivePlane.pointCount_eq P L l
  have hpc : Nat.card {q : P // q ∈ l} = n + 1 := by rw [hpc0, ho]
  have hcP : Nat.card P = n ^ 2 + n + 1 := by
    haveI : Fintype P := Fintype.ofFinite P
    have h : Fintype.card P = Configuration.ProjectivePlane.order P L ^ 2 +
        Configuration.ProjectivePlane.order P L + 1 :=
      Configuration.ProjectivePlane.card_points _ _
    rw [ho] at h
    rw [Nat.card_eq_fintype_card, h]
  have hsplit : Nat.card ({q : P // q ∈ l} ⊕ {q : P // ¬ q ∈ l}) = Nat.card P :=
    Nat.card_congr (Equiv.sumCompl (fun q : P => q ∈ l))
  rw [Nat.card_sum, hpc, hcP] at hsplit
  have haff : Nat.card {q : P // ¬ q ∈ l} = n ^ 2 := by
    generalize n ^ 2 = N at hsplit ⊢
    omega
  let e : {q : P // q ∈ l} ≃ Fin (n+1) := Finite.equivFinOfCardEq hpc
  have hcoord : ∀ i : Fin (n+1), ∃ φ : L → Fin n, ∀ m m' : L,
      (e.symm i).1 ∈ m → (e.symm i).1 ∈ m' → m ≠ l → m' ≠ l → φ m = φ m' → m = m' :=
    fun i => coord_map P L n hn ho l (e.symm i).1 (e.symm i).2
  choose φ hφ using hcoord
  have hln : ∀ (q : {q : P // ¬ q ∈ l}) (i : Fin (n+1)),
      ∃ m : L, q.1 ∈ m ∧ (e.symm i).1 ∈ m := by
    intro q i
    have hne : q.1 ≠ (e.symm i).1 := by
      intro h
      apply q.2
      rw [h]
      exact (e.symm i).2
    exact ⟨(Configuration.HasLines.mkLine hne : L), Configuration.HasLines.mkLine_ax hne⟩
  choose ln hq hi using hln
  have hnl : ∀ q i, ln q i ≠ l := by
    intro q i h
    have h2 := hq q i
    rw [h] at h2
    exact q.2 h2
  have key : ∀ (q q' : {q : P // ¬ q ∈ l}) (i j : Fin (n+1)), i ≠ j →
      φ i (ln q i) = φ i (ln q' i) → φ j (ln q j) = φ j (ln q' j) → q = q' := by
    intro q q' i j hij e1 e2
    have f1 : ln q i = ln q' i := hφ i _ _ (hi q i) (hi q' i) (hnl q i) (hnl q' i) e1
    have f2 : ln q j = ln q' j := hφ j _ _ (hi q j) (hi q' j) (hnl q j) (hnl q' j) e2
    have g1 : q'.1 ∈ ln q i := by rw [f1]; exact hq q' i
    have g2 : q'.1 ∈ ln q j := by rw [f2]; exact hq q' j
    rcases Configuration.Nondegenerate.eq_or_eq (hq q i) g1 (hq q j) g2 with h | h
    · exact Subtype.ext h
    · exfalso
      have k1 : (e.symm j).1 ∈ ln q i := by rw [h]; exact hi q j
      rcases Configuration.Nondegenerate.eq_or_eq (hi q i) k1
        (e.symm i).2 (e.symm j).2 with h' | h'
      · exact hij (e.symm.injective (Subtype.ext h'))
      · exact hnl q i h'
  haveI fA : Fintype {q : P // ¬ q ∈ l} := Fintype.ofFinite _
  let word : {q : P // ¬ q ∈ l} → (Fin (n+1) → Fin n) := fun q i => φ i (ln q i)
  obtain ⟨i0, j0, _, hij0, _, _⟩ := three_pos hn
  have hinj : Function.Injective word := fun q q' h =>
    key q q' i0 j0 hij0 (congrFun h i0) (congrFun h j0)
  have hTD : TwoDetermined n (Finset.univ.image word) := by
    intro u hu v hv i j hij e1 e2
    obtain ⟨q, _, hqu⟩ := Finset.mem_image.1 hu
    obtain ⟨q', _, hqv⟩ := Finset.mem_image.1 hv
    subst hqu
    subst hqv
    exact congrArg word (key q q' i j hij e1 e2)
  have hfin := R n hn hnp _ hTD
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ,
    ← Nat.card_eq_fintype_card, haff] at hfin
  generalize n ^ 2 = N at hfin
  omega
