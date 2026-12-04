-- @@ Hyp
/-- F4 is the last Fermat prime: `2^(2^n) + 1` is composite for every `n > 4`.
Since `2^(2^n) + 1 > 1`, being composite is the same as not being prime. -/
def Hypothesis : Prop :=
  ∀ n : ℕ, 4 < n → ¬ Nat.Prime (2 ^ (2 ^ n) + 1)

-- @@ Stmt
/-- The only primes that are one more than a power of two are 2, 3, 5, 17, 257, 65537. -/
def Result : Prop :=
  ∀ p : ℕ, Nat.Prime p → (∃ k : ℕ, p = 2 ^ k + 1) →
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 17 ∨ p = 257 ∨ p = 65537

-- @@ Proof
open Nat in
theorem main : Hypothesis → Result := by
  intro H p hp hk
  obtain ⟨k, rfl⟩ := hk
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · subst h0
    left
    norm_num
  · obtain ⟨m, rfl⟩ := pow_of_pow_add_prime (a := 2) (by norm_num) (by omega) hp
    have hm : m ≤ 4 := by
      by_contra hc
      exact H m (by omega) hp
    interval_cases m <;> norm_num

theorem reverse : Result → Hypothesis := by
  intro R n hn hp
  have h := R _ hp ⟨2 ^ n, rfl⟩
  have h1 : 2 ^ 5 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have h2 : 2 ^ (2 ^ 5) ≤ 2 ^ (2 ^ n) := Nat.pow_le_pow_right (by norm_num) h1
  have h3 : (2 : ℕ) ^ (2 ^ 5) = 4294967296 := by norm_num
  rw [h3] at h2
  generalize 2 ^ (2 ^ n) = x at h h2
  omega
