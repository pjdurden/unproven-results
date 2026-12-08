-- @@ Hyp
/-- F4 is the last Fermat prime: `2^(2^n) + 1` is composite for every `n > 4`.
Since `2^(2^n) + 1 > 1`, being composite is the same as not being prime. -/
def Hypothesis : Prop :=
  ∀ n : ℕ, 4 < n → ¬ Nat.Prime (2 ^ (2 ^ n) + 1)

-- @@ Stmt
/-- The primes of the form `2^k + 1` are exactly those with `k ∈ {0,1,2,4,8,16}`,
i.e. the primes 2, 3, 5, 17, 257, 65537. -/
def Result : Prop :=
  ∀ k : ℕ, Nat.Prime (2 ^ k + 1) ↔ k ∈ ({0, 1, 2, 4, 8, 16} : Finset ℕ)

-- @@ Proof
open Nat

theorem main : Hypothesis → Result := by
  intro hyp k
  constructor
  · intro hp
    rcases Nat.eq_zero_or_pos k with h0 | hk
    · subst h0
      simp
    obtain ⟨m, rfl⟩ := pow_of_pow_add_prime (by norm_num : 1 < 2) hk.ne' hp
    by_cases hm : 4 < m
    · exact absurd hp (hyp m hm)
    · have hm' : m ≤ 4 := by omega
      interval_cases m <;> norm_num
  · intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h | h | h | h <;> subst h <;> norm_num

theorem reverse : Result → Hypothesis := by
  intro hR n hn hp
  have h := (hR (2 ^ n)).mp hp
  have h32 : 2 ^ 5 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (show 5 ≤ n by omega)
  norm_num at h32
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  generalize 2 ^ n = x at h h32
  omega
