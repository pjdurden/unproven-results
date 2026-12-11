-- @@ Hyp
/-- F4 is the last Fermat prime: `2^(2^n) + 1` is composite for every `n > 4`.
Since `2^(2^n) + 1 > 1`, being composite is the same as not being prime. -/
def Hypothesis : Prop :=
  ∀ n : ℕ, 4 < n → ¬ Nat.Prime (2 ^ (2 ^ n) + 1)

-- @@ Stmt
/-- For every `k ≥ 32`, every `m` with `φ m = 2 ^ k` is divisible by `2 ^ (k - 30)`. -/
def Result : Prop :=
  ∀ m k : ℕ, 32 ≤ k → Nat.totient m = 2 ^ k → 2 ^ (k - 30) ∣ m

-- @@ Proof
theorem fermat_factor (H : Hypothesis) {p o j : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hpo : p ∣ o) (h : Nat.totient o = 2 ^ j) : p ∣ 4294967295 := by
  have h1 : p - 1 ∣ 2 ^ j := by
    have := Nat.totient_dvd_of_dvd hpo
    rwa [Nat.totient_prime hp, h] at this
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h1
  have hp1 : p = 2 ^ i + 1 := by
    rw [← hi]
    have := hp.two_le
    omega
  have hi0 : i ≠ 0 := by
    rintro rfl
    apply hp2
    rw [hp1]
    norm_num
  obtain ⟨t, ht⟩ := Nat.pow_of_pow_add_prime (by norm_num : 1 < 2) hi0
    (by rw [← hp1]; exact hp)
  have ht4 : t ≤ 4 := by
    by_contra hc
    apply H t (not_le.mp hc)
    rw [← ht, ← hp1]
    exact hp
  subst ht
  rw [hp1]
  interval_cases t <;> exact Nat.dvd_of_mod_eq_zero (by norm_num)

theorem sq_not_dvd {p o j : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (h : Nat.totient o = 2 ^ j) : ¬ p ^ 2 ∣ o := by
  intro hd
  have := Nat.totient_dvd_of_dvd hd
  rw [Nat.totient_prime_pow hp (by norm_num), h] at this
  have hp' : p ∣ 2 ^ j := by
    refine dvd_trans ?_ this
    rw [show 2 - 1 = 1 from rfl, pow_one]
    exact dvd_mul_right p (p - 1)
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow hp'))

theorem odd_bound (H : Hypothesis) {o j : ℕ} (ho : Odd o)
    (h : Nat.totient o = 2 ^ j) : j ≤ 31 := by
  have ho0 : o ≠ 0 := by
    rintro rfl
    obtain ⟨r, hr⟩ := ho
    omega
  have hdvd : o ∣ 4294967295 := by
    rw [← Nat.factorization_le_iff_dvd ho0 (show (4294967295 : ℕ) ≠ 0 by norm_num),
      Finsupp.le_def]
    intro p
    by_cases hp : p.Prime
    · by_cases hpo : p ∣ o
      · have hp2 : p ≠ 2 := by
          rintro rfl
          obtain ⟨r, hr⟩ := ho
          obtain ⟨s, hs⟩ := hpo
          omega
        have h1 : p ∣ 4294967295 := fermat_factor H hp hp2 hpo h
        have h2 : ¬ p ^ 2 ∣ o := sq_not_dvd hp hp2 h
        have h3 : o.factorization p ≤ 1 := by
          by_contra hc
          exact h2 ((hp.pow_dvd_iff_le_factorization ho0).2 (by omega))
        have h4 : 1 ≤ (4294967295 : ℕ).factorization p :=
          (hp.dvd_iff_one_le_factorization (show (4294967295 : ℕ) ≠ 0 by norm_num)).1 h1
        omega
      · rw [Nat.factorization_eq_zero_of_not_dvd hpo]
        exact Nat.zero_le _
    · have hz : o.factorization p = 0 := by
        rw [Nat.factorization_eq_zero_iff]
        exact Or.inl hp
      rw [hz]
      exact Nat.zero_le _
  have hle : 2 ^ j ≤ 4294967295 := by
    rw [← h]
    exact (Nat.totient_le o).trans (Nat.le_of_dvd (by norm_num) hdvd)
  by_contra hj
  have h32 : (2 : ℕ) ^ 32 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
  exact absurd (h32.trans hle) (by norm_num)

theorem main : Hypothesis → Result := by
  intro H m k hk h
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [Nat.totient_zero] at h
    exact absurd h.symm (pow_ne_zero _ (by norm_num))
  obtain ⟨a, o, ho, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hm0
  have h2 : ¬ 2 ∣ o := by
    rintro ⟨s, hs⟩
    obtain ⟨r, hr⟩ := ho
    omega
  have hcop : Nat.Coprime (2 ^ a) o :=
    Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 h2)
  rw [Nat.totient_mul hcop] at h
  rcases Nat.eq_zero_or_pos a with ha | ha
  · subst ha
    rw [pow_zero, Nat.totient_one, one_mul] at h
    exact absurd (odd_bound H ho h) (by omega)
  · rw [Nat.totient_prime_pow Nat.prime_two ha] at h
    have hφ : Nat.totient o ∣ 2 ^ k := Dvd.intro_left _ h
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hφ
    have hj31 := odd_bound H ho hj
    rw [hj, show (2 : ℕ) - 1 = 1 from rfl, mul_one, ← pow_add] at h
    have hk' : a - 1 + j = k := Nat.pow_right_injective (le_refl 2) h
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega)) o

theorem reverse : Result → Hypothesis := by
  intro R n hn hp
  have hk : 32 ≤ 2 ^ n := by
    calc (32 : ℕ) = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
  have htot : Nat.totient (2 ^ (2 ^ n) + 1) = 2 ^ (2 ^ n) := by
    rw [Nat.totient_prime hp]
    simp
  have hd := R _ _ hk htot
  have hne : 2 ^ n - 30 ≠ 0 :=
    Nat.sub_ne_zero_of_lt (lt_of_lt_of_le (by norm_num) hk)
  have h2 : 2 ∣ 2 ^ (2 ^ n) + 1 := dvd_trans (dvd_pow_self 2 hne) hd
  have hne' : 2 ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  have h21 : 2 ∣ 1 := (Nat.dvd_add_right (dvd_pow_self 2 hne')).1 h2
  have := Nat.le_of_dvd one_pos h21
  omega
