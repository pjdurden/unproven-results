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
/-- Non-uniform sunflower bound: every family of more than `D ^ k` distinct sets,
each of size at most `k`, contains `r` distinct sets forming a sunflower. -/
def Result : Prop :=
  ∀ r : ℕ, ∃ D : ℕ, ∀ k : ℕ, ∀ F : Finset (Finset ℕ),
    (∀ A ∈ F, A.card ≤ k) → D ^ k < F.card →
      ∃ S : Finset (Finset ℕ), S ⊆ F ∧ S.card = r ∧ IsSunflowerFamily S

-- @@ Proof
lemma succ_le_two_pow' (k : ℕ) : k + 1 ≤ 2 ^ k := by
  induction k with
  | zero => simp
  | succ n ih => rw [pow_succ]; omega

theorem main : Hypothesis → Result := by
  intro h r
  obtain ⟨C, hC⟩ := h r
  refine ⟨2 * (C + 1), ?_⟩
  intro k F hF hcard
  by_contra hno
  have hbound : ∀ j ∈ Finset.range (k + 1),
      (F.filter (fun A => A.card = j)).card ≤ (C + 1) ^ k := by
    intro j hj
    have hj' : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    by_contra hlt
    push_neg at hlt
    apply hno
    have h1 : C ^ j < (F.filter (fun A => A.card = j)).card := by
      calc C ^ j ≤ (C + 1) ^ j := Nat.pow_le_pow_left (Nat.le_succ C) j
        _ ≤ (C + 1) ^ k := Nat.pow_le_pow_right (Nat.succ_pos C) hj'
        _ < _ := hlt
    obtain ⟨S, hS, hSc, hSf⟩ := hC j (F.filter (fun A => A.card = j))
      (fun A hA => (Finset.mem_filter.mp hA).2) h1
    exact ⟨S, hS.trans (Finset.filter_subset _ _), hSc, hSf⟩
  have hunion : F.card = ∑ j ∈ Finset.range (k + 1),
      (F.filter (fun A => A.card = j)).card := by
    apply Finset.card_eq_sum_card_fiberwise
    intro A hA
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hF A hA))
  have hsum : ∑ j ∈ Finset.range (k + 1), (F.filter (fun A => A.card = j)).card
      ≤ (k + 1) * (C + 1) ^ k := by
    calc _ ≤ ∑ j ∈ Finset.range (k + 1), (C + 1) ^ k := Finset.sum_le_sum hbound
      _ = (k + 1) * (C + 1) ^ k := by simp
  have hfin : (k + 1) * (C + 1) ^ k ≤ (2 * (C + 1)) ^ k := by
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ (succ_le_two_pow' k)
  exact absurd hcard (not_lt.mpr (by rw [hunion]; exact hsum.trans hfin))

theorem reverse : Result → Hypothesis := by
  intro h r
  obtain ⟨D, hD⟩ := h r
  exact ⟨D, fun k F hF hc => hD k F (fun A hA => (hF A hA).le) hc⟩
