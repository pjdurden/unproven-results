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
/-- A family `S` of finite sets is a sunflower if every two distinct members
have the same intersection (the kernel `Y`). -/
def IsSunflowerFamily' (S : Finset (Finset ℕ)) : Prop :=
  ∃ Y : Finset ℕ, ∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∩ B = Y

/-- Single-exponential sunflower bound for families of sets of size at most `k`. -/
def Result : Prop :=
  ∀ r : ℕ, ∃ D : ℕ, ∀ k : ℕ, ∀ F : Finset (Finset ℕ),
    (∀ A ∈ F, A.card ≤ k) → D ^ k < F.card →
      ∃ S : Finset (Finset ℕ), S ⊆ F ∧ S.card = r ∧ IsSunflowerFamily' S

-- @@ Proof
theorem wild_succ_le_two_pow (k : ℕ) : k + 1 ≤ 2 ^ k := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    omega

theorem main : Hypothesis → Result := by
  intro hyp r
  obtain ⟨C, hC⟩ := hyp r
  refine ⟨2 * (C + 1), ?_⟩
  intro k F hF hcard
  have h1 : (k + 1) * (C + 1) ^ k ≤ (2 * (C + 1)) ^ k := by
    rw [mul_pow]
    exact Nat.mul_le_mul (wild_succ_le_two_pow k) le_rfl
  have hmaps : ∀ a ∈ F, Finset.card a ∈ Finset.range (k + 1) := fun a ha =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (hF a ha))
  have hn : (Finset.range (k + 1)).card * (C + 1) ^ k < F.card := by
    rw [Finset.card_range]
    exact lt_of_le_of_lt h1 hcard
  obtain ⟨y, hy, hlt⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps hn
  have hyk : y ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hy)
  have hpow : C ^ y ≤ (C + 1) ^ k :=
    le_trans (Nat.pow_le_pow_left (Nat.le_succ C) y)
      (Nat.pow_le_pow_right (Nat.succ_pos C) hyk)
  have hG : ∀ A ∈ F.filter (fun x => Finset.card x = y), A.card = y := fun A hA =>
    (Finset.mem_filter.mp hA).2
  obtain ⟨S, hS, hSr, hSun⟩ :=
    hC y (F.filter (fun x => Finset.card x = y)) hG (lt_of_le_of_lt hpow hlt)
  obtain ⟨Y, hY⟩ := hSun
  exact ⟨S, Finset.Subset.trans hS (Finset.filter_subset _ _), hSr, ⟨Y, hY⟩⟩

theorem reverse : Result → Hypothesis := by
  intro hres r
  obtain ⟨D, hD⟩ := hres r
  refine ⟨D, ?_⟩
  intro k F hF hcard
  obtain ⟨S, hS, hSr, Y, hY⟩ := hD k F (fun A hA => le_of_eq (hF A hA)) hcard
  exact ⟨S, hS, hSr, ⟨Y, hY⟩⟩
