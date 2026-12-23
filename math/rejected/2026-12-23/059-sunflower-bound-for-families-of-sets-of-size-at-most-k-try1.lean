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
/-- Uniform sunflower bound for families of sets of size at most `k`. -/
def Result : Prop :=
  ∀ r : ℕ, ∃ D : ℕ, ∀ k : ℕ, ∀ F : Finset (Finset ℕ),
    (∀ A ∈ F, A.card ≤ k) → D ^ k < F.card →
      ∃ S : Finset (Finset ℕ), S ⊆ F ∧ S.card = r ∧ IsSunflowerFamily S

-- @@ Proof
theorem wild_succ_le_two_pow (k : ℕ) : k + 1 ≤ 2 ^ k := by
  induction k with
  | zero => simp
  | succ n ih => rw [pow_succ]; omega

theorem main : Hypothesis → Result := by
  intro h r
  obtain ⟨C, hC⟩ := h r
  refine ⟨2 * (C + 1), ?_⟩
  intro k F hF hcard
  have key : (Finset.range (k + 1)).card * (C + 1) ^ k < F.card := by
    rw [Finset.card_range]
    calc (k + 1) * (C + 1) ^ k ≤ 2 ^ k * (C + 1) ^ k :=
          Nat.mul_le_mul_right _ (wild_succ_le_two_pow k)
      _ = (2 * (C + 1)) ^ k := (mul_pow _ _ _).symm
      _ < F.card := hcard
  obtain ⟨j, hj, hlt⟩ :=
    Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to (f := Finset.card)
      (fun A hA => Finset.mem_range.mpr (Nat.lt_succ_of_le (hF A hA))) key
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hCj : C ^ j < (F.filter fun A => A.card = j).card := by
    calc C ^ j ≤ (C + 1) ^ j := Nat.pow_le_pow_left (Nat.le_succ C) j
      _ ≤ (C + 1) ^ k := Nat.pow_le_pow_right (Nat.succ_pos C) hjk
      _ < _ := hlt
  obtain ⟨S, hS, hSr, hsun⟩ :=
    hC j (F.filter fun A => A.card = j) (fun A hA => (Finset.mem_filter.mp hA).2) hCj
  exact ⟨S, hS.trans (Finset.filter_subset _ _), hSr, hsun⟩

theorem reverse : Result → Hypothesis := by
  intro h r
  obtain ⟨D, hD⟩ := h r
  exact ⟨D, fun k F hF hc => hD k F (fun A hA => (hF A hA).le) hc⟩
