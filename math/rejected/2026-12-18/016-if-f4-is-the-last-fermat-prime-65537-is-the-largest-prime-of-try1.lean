-- @@ Hyp
/-- F4 is the last Fermat prime: `2^(2^n) + 1` is composite for every `n > 4`.
Since `2^(2^n) + 1 > 1`, being composite is the same as not being prime. -/
def Hypothesis : Prop :=
  ∀ n : ℕ, 4 < n → ¬ Nat.Prime (2 ^ (2 ^ n) + 1)

-- @@ Stmt
/-- Every prime of the form `2^k + 1` is one of 2, 3, 5, 17, 257, 65537. -/
def Result : Prop :=
  ∀ k : ℕ, Nat.Prime (2 ^ k + 1) →
    2 ^ k + 1 ∈ ({2, 3, 5, 17, 257, 65537} : Finset ℕ)

-- @@ Proof
open Nat in
theorem exp_is_pow_two {k : ℕ} (hk : k ≠ 0) (hp : Nat.Prime (2 ^ k + 1)) :
    ∃ m : ℕ, k = 2 ^ m :=
  pow_of_pow_add_prime (by norm_num) hk hp

theorem main : Hypothesis → Result := by
  intro h k hp
  rcases Nat.eq_zero_or_pos k with hk0 | hk
  · subst hk0
    first | simp | decide | norm_num
  · obtain ⟨m, rfl⟩ := exp_is_pow_two hk.ne' hp
    have hm : m ≤ 4 := by
      by_contra hc
      exact h m (by omega) hp
    interval_cases m <;> first | simp | decide | norm_num

theorem reverse : Result → Hypothesis := by
  intro hR n hn hp
  have hmem := hR (2 ^ n) hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  have hle : (4294967296 : ℕ) ≤ 2 ^ (2 ^ n) := by
    calc (4294967296 : ℕ) = 2 ^ (2 ^ 5) := by norm_num
      _ ≤ 2 ^ (2 ^ n) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))
  rcases hmem with h1 | h1 | h1 | h1 | h1 | h1 <;> omega
