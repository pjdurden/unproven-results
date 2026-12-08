-- @@ Hyp
/-- F4 is the last Fermat prime: `2^(2^n) + 1` is composite for every `n > 4`.
Since `2^(2^n) + 1 > 1`, being composite is the same as not being prime. -/
def Hypothesis : Prop :=
  ∀ n : ℕ, 4 < n → ¬ Nat.Prime (2 ^ (2 ^ n) + 1)

-- @@ Stmt
/-- No odd number has totient `2^k` with `k ≥ 32`. -/
def Result : Prop :=
  ∀ n k : ℕ, Odd n → Nat.totient n = 2 ^ k → k ≤ 31

-- @@ Proof
open Nat in
lemma fermat_cases (h : Hypothesis) {p j : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (hj : p = 2 ^ j + 1) :
    p = 3 ∨ p = 5 ∨ p = 17 ∨ p = 257 ∨ p = 65537 := by
  have hj0 : j ≠ 0 := by
    rintro rfl
    apply hp2
    simpa using hj
  subst hj
  obtain ⟨m, rfl⟩ := pow_of_pow_add_prime (by norm_num) hj0 hp
  by_cases hm : 4 < m
  · exact absurd hp (h m hm)
  · have hm4 : m ≤ 4 := by omega
    interval_cases m <;> norm_num

lemma odd_dvd (h : Hypothesis) (n : ℕ) :
    Odd n → (∃ k, Nat.totient n = 2 ^ k) → n ∣ 4294967295 := by
  induction n using Nat.strong_induction_on
  rename_i n ih
  intro hn hk
  obtain ⟨k, hk⟩ := hk
  by_cases hn1 : n = 1
  · subst hn1
    exact one_dvd _
  obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn1
  obtain ⟨m, rfl⟩ := hpn
  have hp2 : p ≠ 2 := by
    rintro rfl
    obtain ⟨r, hr⟩ := hn
    omega
  have hmodd : Odd m := (Nat.odd_mul.mp hn).2
  have hmpos : 0 < m := by
    obtain ⟨r, hr⟩ := hmodd
    omega
  have hlt : m < p * m := by
    have := hp.two_le
    nlinarith
  by_cases hpm : p ∣ m
  · exfalso
    rw [Nat.totient_mul_of_dvd hpm] at hk
    have hdv : p ∣ 2 ^ k := Dvd.intro _ hk
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hdv))
  · have hcop : Nat.Coprime p m := (Nat.Prime.coprime_iff_not_dvd hp).mpr hpm
    rw [Nat.totient_mul hcop, Nat.totient_prime hp] at hk
    have hd1 : p - 1 ∣ 2 ^ k := Dvd.intro _ hk
    have hd2 : Nat.totient m ∣ 2 ^ k := Dvd.intro_left _ hk
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd1
    obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd2
    have hmN := ih m hlt hmodd ⟨i, hi⟩
    have hpj : p = 2 ^ j + 1 := by
      have := hp.two_le
      generalize 2 ^ j = t at hj ⊢
      omega
    have hpN : p ∣ 4294967295 := by
      rcases fermat_cases h hp hp2 hpj with rfl | rfl | rfl | rfl | rfl <;> norm_num
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hpN hmN

lemma totient_N : Nat.totient 4294967295 = 2 ^ 31 := by
  have e : (4294967295 : ℕ) = 3 * 5 * 17 * 257 * 65537 := by norm_num
  have h1 : Nat.Coprime (3 * 5 * 17 * 257) 65537 := by norm_num
  have h2 : Nat.Coprime (3 * 5 * 17) 257 := by norm_num
  have h3 : Nat.Coprime (3 * 5) 17 := by norm_num
  have h4 : Nat.Coprime 3 5 := by norm_num
  have p1 : Nat.Prime 3 := by norm_num
  have p2 : Nat.Prime 5 := by norm_num
  have p3 : Nat.Prime 17 := by norm_num
  have p4 : Nat.Prime 257 := by norm_num
  have p5 : Nat.Prime 65537 := by norm_num
  rw [e, Nat.totient_mul h1, Nat.totient_mul h2, Nat.totient_mul h3, Nat.totient_mul h4,
    Nat.totient_prime p1, Nat.totient_prime p2, Nat.totient_prime p3,
    Nat.totient_prime p4, Nat.totient_prime p5]
  norm_num

theorem main : Hypothesis → Result := by
  intro h n k hn hk
  have hd := Nat.totient_dvd_of_dvd (odd_dvd h n hn ⟨k, hk⟩)
  rw [hk, totient_N] at hd
  by_contra hlt
  have h32 : 32 ≤ k := by omega
  have h3 : 2 ^ 32 ∣ 2 ^ k := pow_dvd_pow 2 h32
  have h4 := Nat.le_of_dvd (by norm_num) (h3.trans hd)
  norm_num at h4

theorem reverse : Result → Hypothesis := by
  intro hR n hn hp
  have hodd : Odd (2 ^ (2 ^ n) + 1) := by
    have he : Even (2 ^ (2 ^ n)) := Nat.even_pow.mpr ⟨even_two, by positivity⟩
    exact he.add_one
  have ht : Nat.totient (2 ^ (2 ^ n) + 1) = 2 ^ (2 ^ n) := by
    rw [Nat.totient_prime hp]
    simp
  have h1 := hR _ _ hodd ht
  have h2 : 32 ≤ 2 ^ n := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hn)
  linarith
