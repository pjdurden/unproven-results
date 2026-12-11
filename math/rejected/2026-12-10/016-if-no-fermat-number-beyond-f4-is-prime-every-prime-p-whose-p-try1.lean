-- @@ Hyp
/-- F4 is the last Fermat prime: `2^(2^n) + 1` is composite for every `n > 4`.
Since `2^(2^n) + 1 > 1`, being composite is the same as not being prime. -/
def Hypothesis : Prop :=
  ∀ n : ℕ, 4 < n → ¬ Nat.Prime (2 ^ (2 ^ n) + 1)

-- @@ Stmt
/-- Every prime `p` for which `p - 1` has no odd prime factor is at most `65537`. -/
def Result : Prop :=
  ∀ p : ℕ, Nat.Prime p → (∀ q : ℕ, Nat.Prime q → q ∣ p - 1 → q = 2) → p ≤ 65537

-- @@ Proof
open Nat in
theorem main : Hypothesis → Result := by
  intro hH p hp h
  by_cases hp2 : p = 2
  · omega
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hne : p - 1 ≠ 0 := by omega
  have heq := Nat.eq_prime_pow_of_unique_prime_dvd hne (fun {d} hd hdn => h d hd hdn)
  generalize hkdef : (p - 1).primeFactorsList.length = k at heq
  have hk : k ≠ 0 := by
    intro hk0
    rw [hk0, pow_zero] at heq
    omega
  have hpk : p = 2 ^ k + 1 := by
    rw [← heq]
    omega
  have hprime : Nat.Prime (2 ^ k + 1) := hpk ▸ hp
  obtain ⟨m, hm⟩ := pow_of_pow_add_prime (a := 2) (by norm_num) hk hprime
  have hpm : p = 2 ^ (2 ^ m) + 1 := by rw [hpk, hm]
  by_cases hm4 : 4 < m
  · exact absurd (hpm ▸ hp) (hH m hm4)
  · have hm' : m ≤ 4 := by omega
    rw [hpm]
    interval_cases m <;> norm_num

theorem reverse : Result → Hypothesis := by
  intro hR n hn hprime
  have hle := hR _ hprime (fun q hq hdvd => by
    rw [Nat.add_sub_cancel] at hdvd
    exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hdvd))
  have h1 : 2 ^ 5 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have h2 : 2 ^ (2 ^ 5) ≤ 2 ^ (2 ^ n) := Nat.pow_le_pow_right (by norm_num) h1
  norm_num at h2
  generalize 2 ^ (2 ^ n) = X at *
  omega
