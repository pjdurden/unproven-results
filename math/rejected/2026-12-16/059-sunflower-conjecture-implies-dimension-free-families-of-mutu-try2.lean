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
/-- The l1 norm of an integer point. -/
def norm1 {d : ℕ} (x : Fin d → ℤ) : ℕ := ∑ i, (x i).natAbs

/-- The l1 distance between two integer points. -/
def dist1 {d : ℕ} (x y : Fin d → ℤ) : ℕ := ∑ i, (x i - y i).natAbs

/-- For each `r` there is `C` such that, in every dimension `d` and for every
radius `k`, any set of more than `C ^ k` integer points of l1 norm at most `k`
contains `r` points lying on a common l1 sphere (centre `m`, radius `s`) which
are pairwise diametrically opposite, that is, at distance exactly `2 * s`. -/
def Result : Prop :=
  ∀ r : ℕ, ∃ C : ℕ, ∀ d k : ℕ, ∀ P : Finset (Fin d → ℤ),
    (∀ x ∈ P, norm1 x ≤ k) → C ^ k < P.card →
      ∃ Q : Finset (Fin d → ℤ), Q ⊆ P ∧ Q.card = r ∧
        ∃ (m : Fin d → ℤ) (s : ℕ),
          (∀ x ∈ Q, dist1 x m = s) ∧
          ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → dist1 x y = 2 * s

-- @@ Proof
/-- Nonzero integers from `0` to `a`, with `a` included. -/
def cell (a : ℤ) : Finset ℤ := Finset.Ioc 0 a ∪ Finset.Ico a 0

theorem mem_cell (a z : ℤ) : z ∈ cell a ↔ (0 < z ∧ z ≤ a) ∨ (a ≤ z ∧ z < 0) := by
  unfold cell
  rw [Finset.mem_union, Finset.mem_Ioc, Finset.mem_Ico]

theorem card_cell (a : ℤ) : (cell a).card = a.natAbs := by
  unfold cell
  rcases le_total 0 a with h | h
  · have h1 : Finset.Ico a 0 = ∅ := Finset.Ico_eq_empty (by omega)
    rw [h1, Finset.union_empty, Int.card_Ioc]
    omega
  · have h1 : Finset.Ioc 0 a = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [h1, Finset.empty_union, Int.card_Ico]
    omega

/-- The median of `0`, `a`, `b`. -/
def gate (a b : ℤ) : ℤ :=
  if 0 ≤ a ∧ 0 ≤ b then min a b else if a ≤ 0 ∧ b ≤ 0 then max a b else 0

theorem cell_inter (a b : ℤ) : cell a ∩ cell b = cell (gate a b) := by
  ext z
  simp only [Finset.mem_inter, mem_cell]
  unfold gate
  split_ifs <;> omega

theorem dist_cell (a b : ℤ) :
    (a - b).natAbs + 2 * (gate a b).natAbs = a.natAbs + b.natAbs := by
  unfold gate
  split_ifs <;> omega

theorem cell_inj {a b : ℤ} (h : cell a = cell b) : a = b := by
  have h1 : a ∈ cell a ↔ a ∈ cell b := by rw [h]
  have h2 : b ∈ cell a ↔ b ∈ cell b := by rw [h]
  rw [mem_cell, mem_cell] at h1 h2
  omega

abbrev Cell (d : ℕ) : Type := Sigma (fun _ : Fin d => ℤ)

/-- The code of an integer point: the disjoint union of its coordinate cells. -/
def code {d : ℕ} (x : Fin d → ℤ) : Finset (Cell d) :=
  Finset.univ.sigma (fun i => cell (x i))

theorem mem_code {d : ℕ} (x : Fin d → ℤ) (i : Fin d) (z : ℤ) :
    (⟨i, z⟩ : Cell d) ∈ code x ↔ z ∈ cell (x i) := by
  unfold code
  simp

theorem code_card {d : ℕ} (x : Fin d → ℤ) : (code x).card = norm1 x := by
  unfold code norm1
  rw [Finset.card_sigma]
  exact Finset.sum_congr rfl (fun i _ => card_cell _)

theorem code_inter {d : ℕ} (x y : Fin d → ℤ) :
    code x ∩ code y = code (fun i => gate (x i) (y i)) := by
  ext ⟨i, z⟩
  simp only [Finset.mem_inter, mem_code, ← cell_inter]

theorem code_injective {d : ℕ} : Function.Injective (code (d := d)) := by
  intro x y h
  funext i
  apply cell_inj
  ext z
  rw [← mem_code x i z, ← mem_code y i z, h]

theorem dist_code {d : ℕ} (x y : Fin d → ℤ) :
    dist1 x y + 2 * (code x ∩ code y).card = norm1 x + norm1 y := by
  rw [code_inter, code_card]
  unfold dist1 norm1
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact dist_cell (x i) (y i)

theorem dist_center {d : ℕ} (x m : Fin d → ℤ) (h : code m ⊆ code x) :
    dist1 x m + norm1 m = norm1 x := by
  have h1 := dist_code x m
  have h2 : code x ∩ code m = code m := Finset.inter_eq_right.mpr h
  rw [h2, code_card] at h1
  omega

theorem pigeon {β : Type} [DecidableEq β] (N : β → ℕ) (P : Finset β) (C k : ℕ)
    (hb : ∀ x ∈ P, N x ≤ k) (h : (2 * (C + 1)) ^ k < P.card) :
    ∃ j, C ^ j < (P.filter (fun x => N x = j)).card := by
  by_contra hcon
  have hcon' : ∀ j, (P.filter (fun x => N x = j)).card ≤ C ^ j :=
    fun j => Nat.le_of_not_lt (fun hj => hcon ⟨j, hj⟩)
  have h1 : P ⊆ (Finset.range (k + 1)).biUnion
      (fun j => P.filter (fun x => N x = j)) := by
    intro x hx
    have hxk := hb x hx
    exact Finset.mem_biUnion.mpr
      ⟨N x, Finset.mem_range.mpr (by omega), Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
  have h2 := Finset.card_le_card h1
  have h3 : ((Finset.range (k + 1)).biUnion
      (fun j => P.filter (fun x => N x = j))).card
      ≤ ∑ j ∈ Finset.range (k + 1), (P.filter (fun x => N x = j)).card :=
    Finset.card_biUnion_le
  have h4 : ∑ j ∈ Finset.range (k + 1), (P.filter (fun x => N x = j)).card
      ≤ ∑ _j ∈ Finset.range (k + 1), (C + 1) ^ k := by
    apply Finset.sum_le_sum
    intro j hj
    have hjk : j ≤ k := by
      have := Finset.mem_range.mp hj
      omega
    exact (hcon' j).trans ((Nat.pow_le_pow_left (Nat.le_succ C) j).trans
      (Nat.pow_le_pow_right (Nat.succ_pos C) hjk))
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at h4
  have h5 : ∀ n : ℕ, n + 1 ≤ 2 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      omega
  have h6 : (k + 1) * (C + 1) ^ k ≤ 2 ^ k * (C + 1) ^ k :=
    Nat.mul_le_mul_right ((C + 1) ^ k) (h5 k)
  rw [mul_pow] at h
  exact absurd h (Nat.not_lt.mpr (h2.trans (h3.trans (h4.trans h6))))

theorem transfer {α β : Type} [DecidableEq α] [DecidableEq β] (e : α ↪ ℕ)
    (E : β → Finset α) (hE : Function.Injective E) {r C k : ℕ}
    (hH : ∀ F : Finset (Finset ℕ), (∀ A ∈ F, A.card = k) → C ^ k < F.card →
      ∃ S : Finset (Finset ℕ), S ⊆ F ∧ S.card = r ∧ IsSunflowerFamily S)
    (P : Finset β) (hk : ∀ x ∈ P, (E x).card = k) (hP : C ^ k < P.card) :
    ∃ Q : Finset β, Q ⊆ P ∧ Q.card = r ∧
      ∀ x ∈ Q, ∀ y ∈ Q, ∀ x' ∈ Q, ∀ y' ∈ Q, x ≠ y → x' ≠ y' →
        E x ∩ E y = E x' ∩ E y' := by
  have hg : Function.Injective (fun x => (E x).map e) :=
    fun x y h => hE (Finset.map_injective e h)
  have hunif : ∀ A ∈ P.image (fun x => (E x).map e), A.card = k := by
    intro A hA
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hA
    show ((E x).map e).card = k
    rw [Finset.card_map]
    exact hk x hx
  have hbig : C ^ k < (P.image (fun x => (E x).map e)).card := by
    rw [Finset.card_image_of_injective _ hg]
    exact hP
  obtain ⟨S, hSF, hSr, Y, hY⟩ := hH _ hunif hbig
  have himg : (P.filter (fun x => (E x).map e ∈ S)).image
      (fun x => (E x).map e) = S := by
    ext A
    constructor
    · intro hA
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hA
      exact (Finset.mem_filter.mp hx).2
    · intro hA
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hSF hA)
      exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hA⟩, rfl⟩
  refine ⟨P.filter (fun x => (E x).map e ∈ S), Finset.filter_subset _ _, ?_, ?_⟩
  · have h1 := Finset.card_image_of_injective
      (P.filter (fun x => (E x).map e ∈ S)) hg
    rw [himg] at h1
    exact h1.symm.trans hSr
  · intro x hx y hy x' hx' y' hy' hne hne'
    have a1 : (E x).map e ∩ (E y).map e = Y :=
      hY _ (Finset.mem_filter.mp hx).2 _ (Finset.mem_filter.mp hy).2
        (fun h => hne (hg h))
    have a2 : (E x').map e ∩ (E y').map e = Y :=
      hY _ (Finset.mem_filter.mp hx').2 _ (Finset.mem_filter.mp hy').2
        (fun h => hne' (hg h))
    have a3 : (E x ∩ E y).map e = (E x' ∩ E y').map e := by
      simp only [Finset.map_inter]
      exact a1.trans a2.symm
    exact Finset.map_injective e a3

theorem main : Hypothesis → Result := by
  intro H r
  obtain ⟨C, hC⟩ := H r
  refine ⟨2 * (C + 1), ?_⟩
  intro d k P hball hcard
  obtain ⟨j, hj⟩ := pigeon (norm1 (d := d)) P C k hball hcard
  have e : Cell d ↪ ℕ := ⟨fun p => Encodable.encode p, Encodable.encode_injective⟩
  have hunif : ∀ x ∈ P.filter (fun x => norm1 x = j), (code x).card = j := by
    intro x hx
    rw [code_card]
    exact (Finset.mem_filter.mp hx).2
  obtain ⟨Q, hQP, hQr, hQ⟩ :=
    transfer e (code (d := d)) code_injective (hC j)
      (P.filter (fun x => norm1 x = j)) hunif hj
  have hn : ∀ x ∈ Q, norm1 x = j := fun x hx => (Finset.mem_filter.mp (hQP hx)).2
  refine ⟨Q, fun x hx => (Finset.mem_filter.mp (hQP hx)).1, hQr, ?_⟩
  by_cases hp : ∃ x0 ∈ Q, ∃ y0 ∈ Q, x0 ≠ y0
  · obtain ⟨x0, hx0, y0, hy0, hne⟩ := hp
    obtain ⟨m, hm⟩ : ∃ m : Fin d → ℤ, code m = code x0 ∩ code y0 :=
      ⟨_, (code_inter x0 y0).symm⟩
    have hc : ∀ x ∈ Q, dist1 x m = j - norm1 m := by
      intro x hx
      have hsub : code m ⊆ code x := by
        intro p hpm
        rw [hm] at hpm
        by_cases hxx : x = x0
        · rw [hxx]
          exact (Finset.mem_inter.mp hpm).1
        · rw [hQ x0 hx0 y0 hy0 x hx x0 hx0 hne hxx] at hpm
          exact (Finset.mem_inter.mp hpm).1
      have h1 := dist_center x m hsub
      have h2 := hn x hx
      omega
    refine ⟨m, j - norm1 m, hc, ?_⟩
    intro x hx y hy hxy
    have h1 := dist_code x y
    rw [hQ x hx y hy x0 hx0 y0 hy0 hxy hne, ← hm, code_card] at h1
    have h2 := hn x hx
    have h3 := hn y hy
    omega
  · rcases Q.eq_empty_or_nonempty with h0 | ⟨x0, hx0⟩
    · refine ⟨0, 0, ?_, ?_⟩
      · intro x hx
        rw [h0] at hx
        exact absurd hx (Finset.notMem_empty x)
      · intro x hx
        rw [h0] at hx
        exact absurd hx (Finset.notMem_empty x)
    · have hall : ∀ x ∈ Q, x = x0 := by
        intro x hx
        by_contra h
        exact hp ⟨x, hx, x0, hx0, h⟩
      refine ⟨x0, 0, ?_, ?_⟩
      · intro x hx
        rw [hall x hx]
        simp [dist1]
      · intro x hx y hy hxy
        exact absurd ((hall x hx).trans (hall y hy).symm) hxy
