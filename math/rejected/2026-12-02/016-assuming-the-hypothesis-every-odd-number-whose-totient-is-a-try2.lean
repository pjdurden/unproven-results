-- @@ Hyp
/-- F4 is the last Fermat prime: `2^(2^n) + 1` is composite for every `n > 4`.
Since `2^(2^n) + 1 > 1`, being composite is the same as not being prime. -/
def Hypothesis : Prop :=
  ∀ n : ℕ, 4 < n → ¬ Nat.Prime (2 ^ (2 ^ n) + 1)

-- @@ Stmt
/-- Every odd number whose Euler totient is a power of two divides `2^32 - 1`
(the product `3 * 5 * 17 * 257 * 65537`). -/
def Result : Prop :=
  ∀ m k : ℕ, Odd m → Nat.totient m = 2 ^ k → m ∣ 2 ^ 32 - 1

-- @@ Proof
theorem prime_factor_fermat (hH : Hypothesis) {m k p : ℕ} (hm : Odd m)
    (hφ : Nat.totient m = 2 ^ k) (hp : p.Prime) (hpm : p ∣ m) : p ∣ 4294967295 := by
  have h1 : Nat.totient p ∣ 2 ^ k := hφ ▸ Nat.totient_dvd_of_dvd hpm
  rw [Nat.totient_prime hp] at h1
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h1
  have hp2 : p ≠ 2 := by
    rintro rfl
    obtain ⟨r, hr⟩ := hm
    obtain ⟨s, hs⟩ := hpm
    omega
  have hpj : p = 2 ^ j + 1 := by
    have := hp.one_lt
    omega
  have hj0 : j ≠ 0 := by
    rintro rfl
    apply hp2
    simpa using hpj
  rw [hpj] at hp
  obtain ⟨t, rfl⟩ := Nat.pow_of_pow_add_prime (by norm_num) hj0 hp
  have ht : t ≤ 4 := by
    by_contra h
    exact hH t (by omega) hp
  rw [hpj]
  interval_cases t
  all_goals first | norm_num | decide

theorem fact_le_one {m k p : ℕ} (hm : Odd m) (hφ : Nat.totient m = 2 ^ k)
    (hp : p.Prime) : m.factorization p ≤ 1 := by
  by_contra h
  have hm0 : m ≠ 0 := by
    rintro rfl
    obtain ⟨r, hr⟩ := hm
    omega
  have hdvd : p ^ 2 ∣ m := (hp.pow_dvd_iff_le_factorization hm0).2 (by omega)
  have h1 : p ^ 1 * (p - 1) ∣ 2 ^ k := by
    rw [← Nat.totient_prime_pow_succ hp 1, ← hφ]
    exact Nat.totient_dvd_of_dvd hdvd
  have h2 : p ∣ 2 ^ k := dvd_trans (by rw [pow_one]; exact dvd_mul_right p _) h1
  have hp2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h2)
  subst hp2
  have h3 : 2 ∣ m := dvd_trans (dvd_pow_self 2 (by norm_num)) hdvd
  obtain ⟨r, hr⟩ := hm
  obtain ⟨s, hs⟩ := h3
  omega

theorem main : Hypothesis → Result := by
  intro hH m k hm hφ
  have hm0 : m ≠ 0 := by
    rintro rfl
    obtain ⟨r, hr⟩ := hm
    omega
  rw [show (2 : ℕ) ^ 32 - 1 = 4294967295 by norm_num]
  refine (Nat.factorization_prime_le_iff_dvd hm0 (by norm_num)).1 ?_
  intro p hp
  by_cases hpm : p ∣ m
  · have h1 := fact_le_one hm hφ hp
    have h2 : p ∣ 4294967295 := prime_factor_fermat hH hm hφ hp hpm
    have h3 : 1 ≤ (4294967295 : ℕ).factorization p :=
      (hp.dvd_iff_one_le_factorization (by norm_num)).1 h2
    omega
  · rw [Nat.factorization_eq_zero_of_not_dvd hpm]
    exact Nat.zero_le _

theorem reverse : Result → Hypothesis := by
  intro hR n hn hp
  have hodd : Odd (2 ^ (2 ^ n) + 1) := by
    have : 2 ^ n ≠ 0 := by positivity
    exact Even.add_one ((Nat.even_pow' this).2 even_two)
  have hφ := Nat.totient_prime hp
  simp only [Nat.add_sub_cancel] at hφ
  have hd := hR _ _ hodd hφ
  have hle : 2 ^ (2 ^ n) + 1 ≤ 2 ^ 32 - 1 := Nat.le_of_dvd (by norm_num) hd
  have h32 : 2 ^ 32 ≤ 2 ^ (2 ^ n) := Nat.pow_le_pow_right (by norm_num) (by
    calc 32 = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega))
  have e : (2 : ℕ) ^ 32 = 4294967296 := by norm_num
  rw [e] at hle h32
  omega
