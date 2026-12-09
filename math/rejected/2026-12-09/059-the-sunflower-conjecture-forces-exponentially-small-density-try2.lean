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
/-- For every number of petals `r` and every base `b` there is `D` such that,
whenever `n ≥ D * k`, every family of `k`-subsets of `{0, ..., n-1}` with no
`r`-sunflower occupies at most a `b ^ (-k)` fraction of all `k`-subsets. -/
def Result : Prop :=
  ∀ r b : ℕ, ∃ D : ℕ, ∀ n k : ℕ, D * k ≤ n → ∀ F : Finset (Finset ℕ),
    F ⊆ (Finset.range n).powersetCard k →
    (∀ S ⊆ F, S.card = r → ¬ IsSunflowerFamily S) →
    F.card * b ^ k ≤ n.choose k

-- @@ Proof
theorem choose_mul_le (a k m : ℕ) : a.choose k * m ≤ (a + m).choose (k + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show a + (m + 1) = (a + m) + 1 by ring, Nat.choose_succ_succ]
    have hmono : a.choose k ≤ (a + m).choose k :=
      Nat.choose_le_choose k (Nat.le_add_right a m)
    rw [Nat.mul_succ]
    linarith

theorem pow_le_choose_mul (m : ℕ) (k : ℕ) : m ^ k ≤ (m * k).choose k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc m ^ (k + 1) = m ^ k * m := pow_succ m k
      _ ≤ (m * k).choose k * m := Nat.mul_le_mul_right m ih
      _ ≤ (m * k + m).choose (k + 1) := choose_mul_le (m * k) k m
      _ = (m * (k + 1)).choose (k + 1) := by
        rw [show m * (k + 1) = m * k + m by ring]

theorem card_le_of_free (h : Hypothesis) (r : ℕ) : ∃ C : ℕ, ∀ k : ℕ,
    ∀ F : Finset (Finset ℕ), (∀ A ∈ F, A.card = k) →
    (∀ S ⊆ F, S.card = r → ¬ IsSunflowerFamily S) → F.card ≤ C ^ k := by
  obtain ⟨C, hC⟩ := h r
  refine ⟨C, fun k F hk hfree => ?_⟩
  by_contra hlt
  obtain ⟨S, hSF, hSr, hS⟩ := hC k F hk (not_le.mp hlt)
  exact hfree S hSF hSr hS

theorem main : Hypothesis → Result := by
  intro h r b
  obtain ⟨C, hC⟩ := card_le_of_free h r
  refine ⟨b * C, fun n k hn F hF hfree => ?_⟩
  have hk : ∀ A ∈ F, A.card = k := fun A hA => (Finset.mem_powersetCard.mp (hF hA)).2
  have h1 : F.card ≤ C ^ k := hC k F hk hfree
  have h2 : (b * C) ^ k ≤ n.choose k :=
    le_trans (pow_le_choose_mul (b * C) k) (Nat.choose_le_choose k hn)
  calc F.card * b ^ k ≤ C ^ k * b ^ k := Nat.mul_le_mul_right _ h1
    _ = (b * C) ^ k := by ring
    _ ≤ n.choose k := h2
