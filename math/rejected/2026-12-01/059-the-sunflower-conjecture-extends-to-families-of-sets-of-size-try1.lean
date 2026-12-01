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
/-- Sunflower conjecture for non-uniform families: more than `C ^ k` sets of
size at most `k` always contain `r` sets of a common size forming a sunflower. -/
def Result : Prop :=
  ∀ r : ℕ, ∃ C : ℕ, ∀ k : ℕ, ∀ F : Finset (Finset ℕ),
    (∀ A ∈ F, A.card ≤ k) → C ^ k < F.card →
      ∃ S : Finset (Finset ℕ), S ⊆ F ∧ S.card = r ∧ IsSunflowerFamily S ∧
        ∀ A ∈ S, ∀ B ∈ S, A.card = B.card

-- @@ Proof
theorem succ_le_two_pow (k : ℕ) : k + 1 ≤ 2 ^ k := by
  induction k with
  | zero => simp
  | succ n ih => rw [pow_succ]; omega

theorem main : Hypothesis → Result := by
  intro h r
  obtain ⟨C, hC⟩ := h r
  refine ⟨2 * (C + 1), ?_⟩
  intro k F hF hcard
  have hmaps : ∀ A ∈ F, A.card ∈ Finset.range (k + 1) := by
    intro A hA
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hF A hA))
  have hbound : (Finset.range (k + 1)).card * (C + 1) ^ k < F.card := by
    rw [Finset.card_range]
    calc (k + 1) * (C + 1) ^ k ≤ 2 ^ k * (C + 1) ^ k :=
          Nat.mul_le_mul_right _ (succ_le_two_pow k)
      _ = (2 * (C + 1)) ^ k := (mul_pow 2 (C + 1) k).symm
      _ < F.card := hcard
  obtain ⟨j, hj, hjcard⟩ :=
    Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps hbound
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hle : C ^ j ≤ (C + 1) ^ k :=
    le_trans (Nat.pow_le_pow_left (Nat.le_succ C) j)
      (Nat.pow_le_pow_right (Nat.succ_pos C) hjk)
  obtain ⟨S, hS, hSr, hSf⟩ := hC j (F.filter (fun A => A.card = j))
    (fun A hA => (Finset.mem_filter.mp hA).2) (lt_of_le_of_lt hle hjcard)
  refine ⟨S, hS.trans (Finset.filter_subset _ _), hSr, hSf, ?_⟩
  intro A hA B hB
  rw [(Finset.mem_filter.mp (hS hA)).2, (Finset.mem_filter.mp (hS hB)).2]

theorem reverse : Result → Hypothesis := by
  intro h r
  obtain ⟨C, hC⟩ := h r
  refine ⟨C, fun k F hF hcard => ?_⟩
  obtain ⟨S, hS, hSr, hSf, -⟩ := hC k F (fun A hA => (hF A hA).le) hcard
  exact ⟨S, hS, hSr, hSf⟩
