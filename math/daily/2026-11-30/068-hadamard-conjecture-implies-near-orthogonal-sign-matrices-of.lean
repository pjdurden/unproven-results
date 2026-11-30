-- @@ Hyp
/-- A square integer matrix of order `n` with entries `1` and `-1` and
pairwise orthogonal rows. -/
def IsSignOrthogonal {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
    ∀ i i' : Fin n, i ≠ i' → ∑ j : Fin n, H i j * H i' j = 0

/-- Hadamard conjecture: for every positive integer `k` there is a Hadamard matrix
of order `4 * k`. -/
def Hypothesis : Prop :=
  ∀ k : ℕ, 0 < k →
    ∃ H : Matrix (Fin (4 * k)) (Fin (4 * k)) ℤ, IsSignOrthogonal H

-- @@ Stmt
/-- For every positive `n` there is an `n × n` sign matrix whose distinct rows have
inner product of absolute value at most `3`. -/
def Result : Prop :=
  ∀ n : ℕ, 0 < n → ∃ A : Matrix (Fin n) (Fin n) ℤ,
    (∀ i j, A i j = 1 ∨ A i j = -1) ∧
      ∀ i i' : Fin n, i ≠ i' → |∑ j : Fin n, A i j * A i' j| ≤ 3

-- @@ Proof
lemma sum_fin_eq_range_dite (m : ℕ) (f : Fin m → ℤ) :
    ∑ j : Fin m, f j = ∑ j ∈ Finset.range m, (if h : j < m then f ⟨j, h⟩ else 0) := by
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [dif_pos j.isLt]

lemma sign_truncate_near_orthogonal {m n : ℕ} (hnm : n ≤ m) (hmn : m ≤ n + 3)
    (H : Matrix (Fin m) (Fin m) ℤ) (hH : IsSignOrthogonal H) :
    ∃ A : Matrix (Fin n) (Fin n) ℤ,
      (∀ i j, A i j = 1 ∨ A i j = -1) ∧
        ∀ i i' : Fin n, i ≠ i' → |∑ j : Fin n, A i j * A i' j| ≤ 3 := by
  obtain ⟨hpm, horth⟩ := hH
  refine ⟨fun i j => H (Fin.castLE hnm i) (Fin.castLE hnm j), fun i j => hpm _ _, ?_⟩
  intro i i' hii'
  have hne : Fin.castLE hnm i ≠ Fin.castLE hnm i' :=
    fun h => hii' (Fin.castLE_injective hnm h)
  have h0 := horth _ _ hne
  set a := Fin.castLE hnm i with ha
  set b := Fin.castLE hnm i' with hb
  let g : ℕ → ℤ := fun j =>
    if h : j < m then H a ⟨j, h⟩ * H b ⟨j, h⟩ else 0
  have hfull : ∑ j : Fin m, H a j * H b j = ∑ j ∈ Finset.range m, g j :=
    sum_fin_eq_range_dite m (fun j => H a j * H b j)
  have htr : ∑ j : Fin n, H a (Fin.castLE hnm j) * H b (Fin.castLE hnm j)
      = ∑ j ∈ Finset.range n, g j := by
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl ?_
    intro j _
    have hj : (j : ℕ) < m := lt_of_lt_of_le j.isLt hnm
    show _ = (if h : (j : ℕ) < m then H a ⟨j, h⟩ * H b ⟨j, h⟩ else 0)
    rw [dif_pos hj]
    rfl
  have hsplit : ∑ j ∈ Finset.range m, g j
      = ∑ j ∈ Finset.range n, g j + ∑ j ∈ Finset.Ico n m, g j :=
    (Finset.sum_range_add_sum_Ico g hnm).symm
  have hg1 : ∀ j, |g j| ≤ 1 := by
    intro j
    show |(if h : j < m then H a ⟨j, h⟩ * H b ⟨j, h⟩ else 0)| ≤ 1
    split_ifs with h
    · rcases hpm a ⟨j, h⟩ with h1 | h1 <;> rcases hpm b ⟨j, h⟩ with h2 | h2 <;>
        simp [h1, h2]
    · simp
  have htail : |∑ j ∈ Finset.Ico n m, g j| ≤ 3 := by
    calc |∑ j ∈ Finset.Ico n m, g j|
        ≤ ∑ j ∈ Finset.Ico n m, |g j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.Ico n m, (1 : ℤ) := Finset.sum_le_sum (fun j _ => hg1 j)
      _ = ((m - n : ℕ) : ℤ) := by
        rw [Finset.sum_const, Nat.card_Ico]
        simp
      _ ≤ 3 := by omega
  have hz : ∑ j : Fin m, H a j * H b j = 0 := h0
  have key : ∑ j : Fin n, H a (Fin.castLE hnm j) * H b (Fin.castLE hnm j)
      = -∑ j ∈ Finset.Ico n m, g j := by
    linarith
  show |∑ j : Fin n, H a (Fin.castLE hnm j) * H b (Fin.castLE hnm j)| ≤ 3
  rw [key, abs_neg]
  exact htail

theorem main : Hypothesis → Result := by
  intro hH n hn
  obtain ⟨H, hS⟩ := hH ((n + 3) / 4) (by omega)
  exact sign_truncate_near_orthogonal (m := 4 * ((n + 3) / 4)) (n := n)
    (by omega) (by omega) H hS
