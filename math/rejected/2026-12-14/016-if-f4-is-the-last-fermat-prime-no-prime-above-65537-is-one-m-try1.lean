-- @@ Hyp
/-- F4 is the last Fermat prime: `2^(2^n) + 1` is composite for every `n > 4`.
Since `2^(2^n) + 1 > 1`, being composite is the same as not being prime. -/
def Hypothesis : Prop :=
  ∀ n : ℕ, 4 < n → ¬ Nat.Prime (2 ^ (2 ^ n) + 1)

-- @@ Stmt
/-- Every prime that is one more than a power of two is at most 65537. -/
def Result : Prop :=
  ∀ p : ℕ, Nat.Prime p → ∀ m : ℕ, p = 2 ^ m + 1 → p ≤ 65537

-- @@ Proof
theorem main : Hypothesis → Result := by
  intro h p hp m hpm
  subst hpm
  rcases Nat.eq_zero_or_pos m with hm0 | hm
  · subst hm0
    norm_num
  · obtain ⟨k, rfl⟩ := Nat.pow_of_pow_add_prime (by norm_num) hm.ne' hp
    by_cases hk : 4 < k
    · exact absurd hp (h k hk)
    · have hk' : k ≤ 4 := by omega
      have h1 : 2 ^ k ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) hk'
      have h2 : 2 ^ (2 ^ k) ≤ 2 ^ (2 ^ 4) := Nat.pow_le_pow_right (by norm_num) h1
      have h3 : (2 : ℕ) ^ (2 ^ 4) = 65536 := by norm_num
      rw [h3] at h2
      generalize 2 ^ (2 ^ k) = X at *
      omega

theorem reverse : Result → Hypothesis := by
  intro hR n hn hp
  have hle := hR _ hp (2 ^ n) rfl
  have h1 : 2 ^ 5 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ (2 ^ 5) ≤ 2 ^ (2 ^ n) := Nat.pow_le_pow_right (by norm_num) h1
  have h3 : (2 : ℕ) ^ (2 ^ 5) = 4294967296 := by norm_num
  rw [h3] at h2
  generalize 2 ^ (2 ^ n) = X at *
  omega
