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
/-- Non-uniform sunflower bound: for each `r` there is a constant `D` such that
every family of more than `D ^ k` distinct sets, each of size at most `k`,
contains `r` distinct sets forming a sunflower. -/
def Result : Prop :=
  ∀ r : ℕ, ∃ D : ℕ, ∀ k : ℕ, ∀ F : Finset (Finset ℕ),
    (∀ A ∈ F, A.card ≤ k) → D ^ k < F.card →
      ∃ S : Finset (Finset ℕ), S ⊆ F ∧ S.card = r ∧ IsSunflowerFamily S

-- @@ Proof
theorem geom_le_succ_pow (C k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), C ^ j ≤ (C + 1) ^ k := by
  rw [add_pow]
  apply Finset.sum_le_sum
  intro j hj
  have hpos : 0 < k.choose j :=
    Nat.choose_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  have h1 : C ^ j * 1 ≤ C ^ j * k.choose j := Nat.mul_le_mul (le_refl _) hpos
  rw [one_pow, mul_one]
  rw [mul_one] at h1
  exact h1

theorem main : Hypothesis → Result := by
  intro h r
  obtain ⟨C, hC⟩ := h r
  refine ⟨C + 1, ?_⟩
  intro k F hF hcard
  by_contra hno
  have hlayer : ∀ j ∈ Finset.range (k + 1),
      (F.filter (fun A => A.card = j)).card ≤ C ^ j := by
    intro j _
    by_contra hlt
    push_neg at hlt
    apply hno
    obtain ⟨S, hS, hSc, hSf⟩ :=
      hC j (F.filter (fun A => A.card = j))
        (fun A hA => (Finset.mem_filter.mp hA).2) hlt
    exact ⟨S, hS.trans (Finset.filter_subset _ _), hSc, hSf⟩
  have hsum : F.card = ∑ j ∈ Finset.range (k + 1),
      (F.filter (fun A => A.card = j)).card :=
    Finset.card_eq_sum_card_fiberwise
      (fun A hA => Finset.mem_range.mpr (Nat.lt_succ_of_le (hF A hA)))
  have hle1 := Finset.sum_le_sum hlayer
  have hgeom := geom_le_succ_pow C k
  have hle : F.card ≤ (C + 1) ^ k := by
    rw [hsum]
    exact hle1.trans hgeom
  exact absurd hcard (not_lt.mpr hle)

theorem reverse : Result → Hypothesis := by
  intro h r
  obtain ⟨D, hD⟩ := h r
  exact ⟨D, fun k F hF hc => hD k F (fun A hA => (hF A hA).le) hc⟩
