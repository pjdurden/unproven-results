-- @@ Hyp
/-- F4 is the last Fermat prime: `2^(2^n) + 1` is composite for every `n > 4`.
Since `2^(2^n) + 1 > 1`, being composite is the same as not being prime. -/
def Hypothesis : Prop :=
  ∀ n : ℕ, 4 < n → ¬ Nat.Prime (2 ^ (2 ^ n) + 1)

-- @@ Stmt
/-- For odd `n`, Euler's totient `φ(n)` is a power of two exactly when
`n` divides `2^32 - 1 = 3 * 5 * 17 * 257 * 65537`. -/
def Result : Prop :=
  ∀ n : ℕ, Odd n → ((∃ k : ℕ, Nat.totient n = 2 ^ k) ↔ n ∣ 2 ^ 32 - 1)

-- @@ Proof
lemma totient_big : Nat.totient (2 ^ 32 - 1) = 2 ^ 31 := by
  have h : (2:ℕ) ^ 32 - 1 = 3 * (5 * (17 * (257 * 65537))) := by norm_num
  have p3 : Nat.Prime 3 := by norm_num
  have p5 : Nat.Prime 5 := by norm_num
  have p17 : Nat.Prime 17 := by norm_num
  have p257 : Nat.Prime 257 := by norm_num
  have p65537 : Nat.Prime 65537 := by norm_num
  have c1 : Nat.Coprime 3 (5 * (17 * (257 * 65537))) := by norm_num
  have c2 : Nat.Coprime 5 (17 * (257 * 65537)) := by norm_num
  have c3 : Nat.Coprime 17 (257 * 65537) := by norm_num
  have c4 : Nat.Coprime 257 65537 := by norm_num
  rw [h, Nat.totient_mul c1, Nat.totient_mul c2, Nat.totient_mul c3,
    Nat.totient_mul c4, Nat.totient_prime p3, Nat.totient_prime p5,
    Nat.totient_prime p17, Nat.totient_prime p257, Nat.totient_prime p65537]
  norm_num

lemma totient_pow_two_of_dvd {n : ℕ} (h : n ∣ 2 ^ 32 - 1) :
    ∃ k : ℕ, Nat.totient n = 2 ^ k := by
  have h1 := Nat.totient_dvd_of_dvd h
  rw [totient_big] at h1
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h1
  exact ⟨k, hk⟩

lemma squarefree_of_totient {n k : ℕ} (hn : Odd n) (hk : Nat.totient n = 2 ^ k) :
    Squarefree n := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have h1 := Nat.totient_dvd_of_dvd hpp
  have e : p * p = p ^ 2 := (sq p).symm
  rw [hk, e, Nat.totient_prime_pow hp (by norm_num : 0 < 2)] at h1
  have h2 : p ∣ 2 ^ k :=
    (dvd_mul_of_dvd_left (dvd_pow_self p (by norm_num : 2 - 1 ≠ 0)) _).trans h1
  have h3 : p = 2 :=
    (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h2)
  subst h3
  exact (Nat.not_even_iff_odd.2 hn) (even_iff_two_dvd.2 ((dvd_mul_right 2 2).trans hpp))

lemma prime_factor_mem (hH : Hypothesis) {n k p : ℕ} (hn : Odd n)
    (hk : Nat.totient n = 2 ^ k) (hp : p.Prime) (hpn : p ∣ n) :
    p ∈ ({3, 5, 17, 257, 65537} : Finset ℕ) := by
  have h1 := Nat.totient_dvd_of_dvd hpn
  rw [hk, Nat.totient_prime hp] at h1
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h1
  have hp2 := hp.two_le
  have hpodd : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.2 hn) (even_iff_two_dvd.2 hpn)
  have hpj : p = 2 ^ j + 1 := by omega
  have hj0 : j ≠ 0 := by
    rintro rfl
    apply hpodd
    simpa using hpj
  have hq : Nat.Prime (2 ^ j + 1) := by rw [← hpj]; exact hp
  obtain ⟨m, rfl⟩ := Nat.pow_of_pow_add_prime (by norm_num) hj0 hq
  have hm : m ≤ 4 := by
    by_contra hm
    exact hH m (by omega) hq
  subst hpj
  interval_cases m <;> simp

lemma dvd_of_totient (hH : Hypothesis) {n k : ℕ} (hn : Odd n)
    (hk : Nat.totient n = 2 ^ k) : n ∣ 2 ^ 32 - 1 := by
  have hsq := squarefree_of_totient hn hk
  have hsub : n.primeFactors ⊆ ({3, 5, 17, 257, 65537} : Finset ℕ) := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp
    exact prime_factor_mem hH hn hk hp.1 hp.2.1
  have hprod : ∏ p ∈ ({3, 5, 17, 257, 65537} : Finset ℕ), p = 2 ^ 32 - 1 := by
    first
      | rfl
      | decide
      | simp [Finset.prod_insert]
      | norm_num [Finset.prod_insert]
  rw [← Nat.prod_primeFactors_of_squarefree hsq, ← hprod]
  exact Finset.prod_dvd_prod_of_subset _ _ _ hsub

theorem main : Hypothesis → Result := by
  intro hH n hn
  constructor
  · rintro ⟨k, hk⟩
    exact dvd_of_totient hH hn hk
  · exact totient_pow_two_of_dvd

theorem reverse : Result → Hypothesis := by
  intro hR n hn hp
  have hodd : Odd (2 ^ (2 ^ n) + 1) := by
    have he : Even (2 ^ (2 ^ n)) := Nat.even_pow.2 ⟨even_two, by positivity⟩
    exact he.add_one
  have htot : Nat.totient (2 ^ (2 ^ n) + 1) = 2 ^ (2 ^ n) := by
    rw [Nat.totient_prime hp]
    simp
  have hd := (hR _ hodd).1 ⟨_, htot⟩
  have hle := Nat.le_of_dvd (by norm_num) hd
  have h32 : 32 ≤ 2 ^ n :=
    le_trans (by norm_num : (32:ℕ) ≤ 2 ^ 5) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h2 : 2 ^ 32 ≤ 2 ^ (2 ^ n) := Nat.pow_le_pow_right (by norm_num) h32
  have h3 : (2:ℕ) ^ 32 - 1 < 2 ^ 32 := by norm_num
  omega
