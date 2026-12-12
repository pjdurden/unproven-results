-- @@ Hyp
/-- F4 is the last Fermat prime: `2^(2^n) + 1` is composite for every `n > 4`.
Since `2^(2^n) + 1 > 1`, being composite is the same as not being prime. -/
def Hypothesis : Prop :=
  ∀ n : ℕ, 4 < n → ¬ Nat.Prime (2 ^ (2 ^ n) + 1)

-- @@ Stmt
/-- Every prime of the form `2^k + 1` is one of `2, 3, 5, 17, 257, 65537`. -/
def Result : Prop :=
  ∀ p k : ℕ, Nat.Prime p → p = 2 ^ k + 1 →
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 17 ∨ p = 257 ∨ p = 65537

-- @@ Proof
open Nat in
theorem main : Hypothesis → Result := by
  intro h p k hp hpk
  subst hpk
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    left
    norm_num
  · obtain ⟨m, rfl⟩ := pow_of_pow_add_prime (by norm_num : 1 < 2) hk.ne' hp
    have hm : m ≤ 4 := by
      by_contra hm
      exact h m (by omega) hp
    interval_cases m <;> norm_num

theorem reverse : Result → Hypothesis := by
  intro h n hn hp
  have h1 : 2 ^ 5 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ (2 ^ 5) ≤ 2 ^ (2 ^ n) := Nat.pow_le_pow_right (by norm_num) h1
  have h3 : (2:ℕ) ^ (2 ^ 5) = 4294967296 := by norm_num
  rw [h3] at h2
  have key := h _ (2 ^ n) hp rfl
  generalize (2:ℕ) ^ (2 ^ n) = x at h2 key
  omega
