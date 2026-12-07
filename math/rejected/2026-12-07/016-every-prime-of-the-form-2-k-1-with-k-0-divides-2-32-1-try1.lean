-- @@ Hyp
/-- F4 is the last Fermat prime: `2^(2^n) + 1` is composite for every `n > 4`.
Since `2^(2^n) + 1 > 1`, being composite is the same as not being prime. -/
def Hypothesis : Prop :=
  ∀ n : ℕ, 4 < n → ¬ Nat.Prime (2 ^ (2 ^ n) + 1)

-- @@ Stmt
/-- Every prime of the form `2^k + 1` with `k > 0` divides `2^32 - 1 = 3 * 5 * 17 * 257 * 65537`. -/
def Result : Prop :=
  ∀ k : ℕ, 0 < k → Nat.Prime (2 ^ k + 1) → 2 ^ k + 1 ∣ 2 ^ 32 - 1

-- @@ Proof
open Nat in
theorem main : Hypothesis → Result := by
  intro h k hk hp
  obtain ⟨m, rfl⟩ := pow_of_pow_add_prime (by norm_num : 1 < 2) hk.ne' hp
  by_cases hm : 4 < m
  · exact absurd hp (h m hm)
  · push_neg at hm
    interval_cases m <;> norm_num [Nat.dvd_iff_mod_eq_zero]

theorem reverse : Result → Hypothesis := by
  intro hR n hn hp
  have hd := hR (2 ^ n) (by positivity) hp
  have hle := Nat.le_of_dvd (by norm_num) hd
  have h5 : 2 ^ 5 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h32' : 32 ≤ 2 ^ n := le_trans (by norm_num) h5
  have h32 : 2 ^ 32 ≤ 2 ^ (2 ^ n) := Nat.pow_le_pow_right (by norm_num) h32'
  have e : (2:ℕ) ^ 32 = 4294967296 := by norm_num
  rw [e] at hle h32
  generalize 2 ^ (2 ^ n) = A at hle h32
  omega
