-- @@ Hyp
/-- F4 is the last Fermat prime: `2^(2^n) + 1` is composite for every `n > 4`.
Since `2^(2^n) + 1 > 1`, being composite is the same as not being prime. -/
def Hypothesis : Prop :=
  ∀ n : ℕ, 4 < n → ¬ Nat.Prime (2 ^ (2 ^ n) + 1)

-- @@ Stmt
/-- Any prime of the form `2^k + 1` with `k > 0` has `k ∣ 16`,
i.e. `k ∈ {1, 2, 4, 8, 16}`. -/
def Result : Prop :=
  ∀ k : ℕ, 0 < k → Nat.Prime (2 ^ k + 1) → k ∣ 16

-- @@ Proof
open Nat

theorem main : Hypothesis → Result := by
  intro h k hk hp
  obtain ⟨m, rfl⟩ := pow_of_pow_add_prime (by norm_num : 1 < 2) hk.ne' hp
  have hm : m ≤ 4 := by
    by_contra hc
    exact h m (by omega) hp
  have h16 := Nat.pow_dvd_pow 2 hm
  simpa using h16

theorem reverse : Result → Hypothesis := by
  intro hR n hn hp
  have hd : 2 ^ n ∣ 16 := hR (2 ^ n) (by positivity) hp
  have hle : 2 ^ n ≤ 16 := Nat.le_of_dvd (by norm_num) hd
  have h5 : 32 ≤ 2 ^ n := by
    calc (32 : ℕ) = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  linarith
