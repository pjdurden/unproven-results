-- @@ Hyp
/-- F4 is the last Fermat prime: `2^(2^n) + 1` is composite for every `n > 4`.
Since `2^(2^n) + 1 > 1`, being composite is the same as not being prime. -/
def Hypothesis : Prop :=
  ∀ n : ℕ, 4 < n → ¬ Nat.Prime (2 ^ (2 ^ n) + 1)

-- @@ Stmt
/-- The primes that exceed a power of two by exactly one are precisely
2, 3, 5, 17, 257 and 65537. -/
def Result : Prop :=
  ∀ p : ℕ, (Nat.Prime p ∧ ∃ k : ℕ, p = 2 ^ k + 1) ↔
    p ∈ ({2, 3, 5, 17, 257, 65537} : Finset ℕ)

-- @@ Proof
open Nat in
theorem main : Hypothesis → Result := by
  intro hH p
  constructor
  · rintro ⟨hp, k, rfl⟩
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      norm_num
    · obtain ⟨m, rfl⟩ := pow_of_pow_add_prime (by norm_num : 1 < 2) hk.ne' hp
      by_cases hm : 4 < m
      · exact absurd hp (hH m hm)
      · interval_cases m <;> norm_num
  · intro hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, 0, by norm_num⟩
    · exact ⟨by norm_num, 1, by norm_num⟩
    · exact ⟨by norm_num, 2, by norm_num⟩
    · exact ⟨by norm_num, 4, by norm_num⟩
    · exact ⟨by norm_num, 8, by norm_num⟩
    · exact ⟨by norm_num, 16, by norm_num⟩

theorem reverse : Result → Hypothesis := by
  intro hR n hn hp
  have h1 := (hR _).mp ⟨hp, 2 ^ n, rfl⟩
  have h2 : 2 ^ 5 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2 ^ (2 ^ 5) ≤ 2 ^ (2 ^ n) := Nat.pow_le_pow_right (by norm_num) h2
  generalize hN : 2 ^ 2 ^ n = N at h1 h3
  norm_num at h3
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1
  omega
