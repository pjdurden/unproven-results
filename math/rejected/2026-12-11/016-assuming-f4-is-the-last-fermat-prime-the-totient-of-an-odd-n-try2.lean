-- @@ Hyp
/-- F4 is the last Fermat prime: `2^(2^n) + 1` is composite for every `n > 4`.
Since `2^(2^n) + 1 > 1`, being composite is the same as not being prime. -/
def Hypothesis : Prop :=
  ∀ n : ℕ, 4 < n → ¬ Nat.Prime (2 ^ (2 ^ n) + 1)

-- @@ Stmt
/-- If `n` is odd and `φ(n) = 2^k`, then `k ≤ 31`. -/
def Result : Prop :=
  ∀ n k : ℕ, Odd n → Nat.totient n = 2 ^ k → k ≤ 31

-- @@ Proof
lemma totient_M : Nat.totient 4294967295 = 2 ^ 31 := by
  rw [show (4294967295 : ℕ) = 3 * (5 * (17 * (257 * 65537))) by norm_num]
  rw [Nat.totient_mul (by norm_num : Nat.Coprime 3 (5 * (17 * (257 * 65537)))),
    Nat.totient_mul (by norm_num : Nat.Coprime 5 (17 * (257 * 65537))),
    Nat.totient_mul (by norm_num : Nat.Coprime 17 (257 * 65537)),
    Nat.totient_mul (by norm_num : Nat.Coprime 257 65537),
    Nat.totient_prime (by norm_num : Nat.Prime 3),
    Nat.totient_prime (by norm_num : Nat.Prime 5),
    Nat.totient_prime (by norm_num : Nat.Prime 17),
    Nat.totient_prime (by norm_num : Nat.Prime 257),
    Nat.totient_prime (by norm_num : Nat.Prime 65537)]
  norm_num

theorem main : Hypothesis → Result := by
  intro hH n k hn hφ
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [Nat.totient_zero] at hφ
    exact (pow_pos (by norm_num : (0:ℕ) < 2) k).ne' hφ.symm
  have key : ∀ p, p.Prime → p ∣ n → p ∣ 4294967295 ∧ ¬ p ^ 2 ∣ n := by
    intro p hp hpn
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.2 hn) (even_iff_two_dvd.2 hpn)
    have hdvd : p - 1 ∣ 2 ^ k := by
      rw [← hφ, ← Nat.totient_prime hp]
      exact Nat.totient_dvd_of_dvd hpn
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hdvd
    have hpj : p = 2 ^ j + 1 := by
      have := hp.one_lt
      omega
    have hj0 : j ≠ 0 := by
      rintro rfl
      apply hp2
      simpa using hpj
    obtain ⟨m, rfl⟩ := Nat.pow_of_pow_add_prime (by norm_num : 1 < 2) hj0
      (by rw [← hpj]; exact hp)
    have hm : m ≤ 4 := by
      by_contra h
      push_neg at h
      exact hH m h (by rw [← hpj]; exact hp)
    refine ⟨?_, ?_⟩
    · rw [hpj]
      interval_cases m <;> norm_num
    · intro h
      have h1 := Nat.totient_dvd_of_dvd h
      rw [hφ, Nat.totient_prime_pow hp (by norm_num)] at h1
      have h3 : p ∣ 2 ^ k :=
        dvd_trans (dvd_mul_of_dvd_left (dvd_pow_self p (by norm_num)) _) h1
      have h4 : p ∣ 2 := hp.dvd_of_dvd_pow h3
      exact hp2 ((Nat.prime_two.eq_one_or_self_of_dvd p h4).resolve_left hp.one_lt.ne')
  have hM : n ∣ 4294967295 := by
    rw [← Nat.factorization_prime_le_iff_dvd hn0 (by norm_num)]
    intro p hp
    by_cases hpn : p ∣ n
    · obtain ⟨h1, h2⟩ := key p hp hpn
      have a : n.factorization p ≤ 1 := by
        by_contra h
        push_neg at h
        exact h2 ((hp.pow_dvd_iff_le_factorization hn0).2 (by omega))
      have b : 1 ≤ (4294967295 : ℕ).factorization p :=
        (hp.pow_dvd_iff_le_factorization (by norm_num)).1 (by rw [pow_one]; exact h1)
      omega
    · rw [Nat.factorization_eq_zero_of_not_dvd hpn]
      exact Nat.zero_le _
  have h := Nat.totient_dvd_of_dvd hM
  rw [hφ, totient_M] at h
  by_contra hk
  push_neg at hk
  have h32 := Nat.le_of_dvd (by norm_num) (dvd_trans (pow_dvd_pow 2 (by omega : 32 ≤ k)) h)
  norm_num at h32

theorem reverse : Result → Hypothesis := by
  intro hR n hn hp
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h2 : 2 ≤ 2 ^ (2 ^ n) := by
    calc (2 : ℕ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (2 ^ n) := Nat.pow_le_pow_right (by norm_num) h1
  have hne : 2 ^ (2 ^ n) + 1 ≠ 2 := by omega
  have hodd := hp.odd_of_ne_two hne
  have ht : Nat.totient (2 ^ (2 ^ n) + 1) = 2 ^ (2 ^ n) := by
    rw [Nat.totient_prime hp]
    simp
  have hle := hR _ _ hodd ht
  have h5 : 32 ≤ 2 ^ n := by
    calc (32 : ℕ) = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  omega
