-- @@ Hyp
/-- F4 is the last Fermat prime: `2^(2^n) + 1` is composite for every `n > 4`.
Since `2^(2^n) + 1 > 1`, being composite is the same as not being prime. -/
def Hypothesis : Prop :=
  ∀ n : ℕ, 4 < n → ¬ Nat.Prime (2 ^ (2 ^ n) + 1)

-- @@ Stmt
/-- If `φ n = 2^k`, then `2^(k-31)` divides `n` (truncated subtraction). -/
def Result : Prop :=
  ∀ n k : ℕ, Nat.totient n = 2 ^ k → 2 ^ (k - 31) ∣ n

-- @@ Proof
theorem fermat_mem (h : Hypothesis) {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) {k : ℕ}
    (hk : p - 1 ∣ 2 ^ k) : p ∈ ({3, 5, 17, 257, 65537} : Finset ℕ) := by
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hk
  have hp2 : p = 2 ^ m + 1 := by
    have := hp.two_le
    omega
  have hm0 : m ≠ 0 := by
    rintro rfl
    apply hodd
    rw [hp2]
    norm_num
  have hpm : Nat.Prime (2 ^ m + 1) := by rw [← hp2]; exact hp
  have hex : ∃ t : ℕ, m = 2 ^ t :=
    Nat.pow_of_pow_add_prime (by norm_num : 1 < 2) hm0 hpm
  obtain ⟨t, ht⟩ := hex
  subst ht
  have ht4 : t ≤ 4 := by
    by_contra hcon
    exact h t (by omega) hpm
  interval_cases t <;> (rw [hp2]; simp)

theorem not_sq_dvd {p d k : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
    (hd : Nat.totient d ∣ 2 ^ k) (hpd : p * p ∣ d) : False := by
  have h1 : Nat.totient (p ^ 2) ∣ Nat.totient d :=
    Nat.totient_dvd_of_dvd (by rw [sq]; exact hpd)
  rw [Nat.totient_prime_pow hp (by norm_num : 0 < 2)] at h1
  have h2 : p ∣ 2 ^ k := by
    have h3 : p ∣ p ^ (2 - 1) * (p - 1) := dvd_mul_of_dvd_left (by simp) _
    exact dvd_trans h3 (dvd_trans h1 hd)
  exact hodd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h2))

theorem odd_dvd (h : Hypothesis) {d k : ℕ} (hodd : ¬ 2 ∣ d)
    (hφ : Nat.totient d ∣ 2 ^ k) : d ∣ 4294967295 := by
  have hsq : Squarefree d := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro x hx hxx
    exact not_sq_dvd hx
      (by rintro rfl; exact hodd (dvd_trans (dvd_mul_right 2 2) hxx)) hφ hxx
  have hsub : d.primeFactors ⊆ ({3, 5, 17, 257, 65537} : Finset ℕ) := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact hodd hpd
    have hdv : p - 1 ∣ 2 ^ k := by
      have h1 := Nat.totient_dvd_of_dvd hpd
      rw [Nat.totient_prime hpp] at h1
      exact dvd_trans h1 hφ
    exact fermat_mem h hpp hp2 hdv
  have hS : ∏ p ∈ ({3, 5, 17, 257, 65537} : Finset ℕ), p = 4294967295 := by
    rfl
  have hD : ∏ p ∈ d.primeFactors, p ∣ ∏ p ∈ ({3, 5, 17, 257, 65537} : Finset ℕ), p :=
    Finset.prod_dvd_prod_of_subset _ _ _ hsub
  calc d = ∏ p ∈ d.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hsq).symm
    _ ∣ ∏ p ∈ ({3, 5, 17, 257, 65537} : Finset ℕ), p := hD
    _ = 4294967295 := hS

theorem totient_big : Nat.totient 4294967295 = 2 ^ 31 := by
  have c1 : Nat.Coprime 3 (5 * (17 * (257 * 65537))) := by norm_num
  have c2 : Nat.Coprime 5 (17 * (257 * 65537)) := by norm_num
  have c3 : Nat.Coprime 17 (257 * 65537) := by norm_num
  have c4 : Nat.Coprime 257 65537 := by norm_num
  have p1 : Nat.Prime 3 := by norm_num
  have p2 : Nat.Prime 5 := by norm_num
  have p3 : Nat.Prime 17 := by norm_num
  have p4 : Nat.Prime 257 := by norm_num
  have p5 : Nat.Prime 65537 := by norm_num
  have e : (4294967295 : ℕ) = 3 * (5 * (17 * (257 * 65537))) := by norm_num
  rw [e, Nat.totient_mul c1, Nat.totient_mul c2, Nat.totient_mul c3, Nat.totient_mul c4,
    Nat.totient_prime p1, Nat.totient_prime p2, Nat.totient_prime p3,
    Nat.totient_prime p4, Nat.totient_prime p5]
  norm_num

theorem main : Hypothesis → Result := by
  intro h n k hn
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [Nat.totient_zero] at hn
    exact absurd hn.symm (by positivity)
  obtain ⟨a, d, hd, hnd⟩ : ∃ a d : ℕ, Odd d ∧ n = 2 ^ a * d :=
    Nat.exists_eq_two_pow_mul_odd hn0
  subst hnd
  have hnd2 : ¬ 2 ∣ d := by
    intro h2
    have := Nat.odd_iff.1 hd
    omega
  have hcop : Nat.Coprime (2 ^ a) d :=
    Nat.Coprime.pow_left a (Nat.prime_two.coprime_iff_not_dvd.2 hnd2)
  rw [Nat.totient_mul hcop] at hn
  have hdφ : Nat.totient d ∣ 2 ^ k := by
    rw [← hn]
    exact dvd_mul_left _ _
  have hdiv := odd_dvd h hnd2 hdφ
  have hle : Nat.totient d ≤ 2 ^ 31 := by
    have h1 := Nat.totient_dvd_of_dvd hdiv
    rw [totient_big] at h1
    exact Nat.le_of_dvd (by positivity) h1
  have h2a : Nat.totient (2 ^ a) ≤ 2 ^ a := Nat.totient_le _
  have hk : 2 ^ k ≤ 2 ^ (a + 31) := by
    rw [← hn, pow_add]
    exact Nat.mul_le_mul h2a hle
  have hk' : k ≤ a + 31 := by
    by_contra hc
    have h3 : 2 ^ (a + 31 + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ] at h3
    have h4 : 0 < 2 ^ (a + 31) := by positivity
    omega
  exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by omega)) d

theorem reverse : Result → Hypothesis := by
  intro hR n hn hp
  have h1 := hR (2 ^ (2 ^ n) + 1) (2 ^ n) (by rw [Nat.totient_prime hp]; simp)
  have h32 : 32 ≤ 2 ^ n := by
    calc (32 : ℕ) = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have h2 : 2 ∣ 2 ^ (2 ^ n - 31) := dvd_pow_self 2 (by omega)
  have h3 : 2 ∣ 2 ^ (2 ^ n) + 1 := dvd_trans h2 h1
  have h4 : 2 ∣ 2 ^ (2 ^ n) := dvd_pow_self 2 (by positivity)
  have h5 : 2 ∣ 1 := (Nat.dvd_add_right h4).1 h3
  omega
