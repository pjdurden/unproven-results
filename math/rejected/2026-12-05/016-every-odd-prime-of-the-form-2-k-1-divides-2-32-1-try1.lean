-- @@ Hyp
/-- F4 is the last Fermat prime: `2^(2^n) + 1` is composite for every `n > 4`.
Since `2^(2^n) + 1 > 1`, being composite is the same as not being prime. -/
def Hypothesis : Prop :=
  ∀ n : ℕ, 4 < n → ¬ Nat.Prime (2 ^ (2 ^ n) + 1)

-- @@ Stmt
/-- Every odd prime that is one more than a power of two divides `2^32 - 1`. -/
def Result : Prop :=
  ∀ k : ℕ, 0 < k → Nat.Prime (2 ^ k + 1) → (2 ^ k + 1) ∣ 2 ^ 32 - 1

-- @@ Proof
theorem main : Hypothesis → Result := by
  intro h k hk hp
  obtain ⟨m, rfl⟩ := Nat.pow_of_pow_add_prime (by norm_num) hk.ne' hp
  have hm : m ≤ 4 := by
    by_contra hc
    exact h m (by omega) hp
  interval_cases m <;> exact Nat.dvd_of_mod_eq_zero (by norm_num)

theorem reverse : Result → Hypothesis := by
  intro h n hn hp
  have hd := h (2 ^ n) (by positivity) hp
  have h1 : 2 ^ 32 ≤ 2 ^ (2 ^ n) :=
    Nat.pow_le_pow_right (by norm_num)
      (le_trans (by norm_num : 32 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by norm_num) hn))
  have e : (2 : ℕ) ^ 32 = 4294967296 := by norm_num
  rw [e] at hd h1
  have h2 := Nat.le_of_dvd (by norm_num) hd
  generalize 2 ^ (2 ^ n) = N at *
  omega
