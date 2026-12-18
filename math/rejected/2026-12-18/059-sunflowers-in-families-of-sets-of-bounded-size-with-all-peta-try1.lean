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
/-- Sunflower bound for families of sets of size at most `k` (mixed sizes):
more than `D ^ k` sets force `r` sets of a common size forming a sunflower. -/
def Result : Prop :=
  ∀ r : ℕ, ∃ D : ℕ, ∀ k : ℕ, ∀ F : Finset (Finset ℕ),
    (∀ A ∈ F, A.card ≤ k) → D ^ k < F.card →
      ∃ S : Finset (Finset ℕ), S ⊆ F ∧ S.card = r ∧ IsSunflowerFamily S ∧
        ∃ j : ℕ, ∀ A ∈ S, A.card = j

-- @@ Proof
lemma succ_le_two_pow (k : ℕ) : k + 1 ≤ 2 ^ k := by
  induction k with
  | zero => simp
  | succ n ih => rw [pow_succ]; omega

theorem main : Hypothesis → Result := by
  intro h r
  obtain ⟨C, hC⟩ := h r
  refine ⟨2 * (C + 1), ?_⟩
  intro k F hF hcard
  by_cases hex : ∃ j ∈ Finset.range (k + 1),
      (C + 1) ^ j < (F.filter (fun A => A.card = j)).card
  · obtain ⟨j, _, hj⟩ := hex
    obtain ⟨S, hS, hSr, hSf⟩ := hC j (F.filter (fun A => A.card = j))
      (fun A hA => (Finset.mem_filter.mp hA).2)
      (lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.le_succ C) j) hj)
    refine ⟨S, Finset.Subset.trans hS (Finset.filter_subset _ _), hSr, hSf, j, ?_⟩
    intro A hA
    exact (Finset.mem_filter.mp (hS hA)).2
  · push_neg at hex
    exfalso
    have hsub : F ⊆ (Finset.range (k + 1)).biUnion
        (fun j => F.filter (fun A => A.card = j)) := by
      intro A hA
      rw [Finset.mem_biUnion]
      exact ⟨A.card, Finset.mem_range.mpr (Nat.lt_succ_of_le (hF A hA)),
        Finset.mem_filter.mpr ⟨hA, rfl⟩⟩
    have hle : F.card ≤ (2 * (C + 1)) ^ k := calc
      F.card ≤ ((Finset.range (k + 1)).biUnion
          (fun j => F.filter (fun A => A.card = j))).card := Finset.card_le_card hsub
      _ ≤ ∑ j ∈ Finset.range (k + 1), (F.filter (fun A => A.card = j)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ j ∈ Finset.range (k + 1), (C + 1) ^ k := by
          apply Finset.sum_le_sum
          intro j hj
          exact le_trans (hex j hj)
            (Nat.pow_le_pow_right (Nat.succ_pos C)
              (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
      _ = (k + 1) * (C + 1) ^ k := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ 2 ^ k * (C + 1) ^ k := Nat.mul_le_mul (succ_le_two_pow k) le_rfl
      _ = (2 * (C + 1)) ^ k := (mul_pow 2 (C + 1) k).symm
    exact absurd (lt_of_le_of_lt hle hcard) (lt_irrefl _)

theorem reverse : Result → Hypothesis := by
  intro h r
  obtain ⟨D, hD⟩ := h r
  refine ⟨D, fun k F hF hc => ?_⟩
  obtain ⟨S, h1, h2, h3, _⟩ := hD k F (fun A hA => le_of_eq (hF A hA)) hc
  exact ⟨S, h1, h2, h3⟩
