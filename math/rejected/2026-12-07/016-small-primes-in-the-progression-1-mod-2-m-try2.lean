-- @@ Hyp
/-- F4 is the last Fermat prime: `2^(2^n) + 1` is composite for every `n > 4`.
Since `2^(2^n) + 1 > 1`, being composite is the same as not being prime. -/
def Hypothesis : Prop :=
  ∀ n : ℕ, 4 < n → ¬ Nat.Prime (2 ^ (2 ^ n) + 1)

-- @@ Stmt
/-- For every `m ≥ 6` there is a prime `p ≡ 1 (mod 2^m)` with `p < 2^(2^(m-2))`. -/
def Result : Prop :=
  ∀ m : ℕ, 6 ≤ m → ∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD 2 ^ m] ∧ p < 2 ^ (2 ^ (m - 2))

-- @@ Proof
theorem two_pow_dvd_of_dvd_fermat {p n : ℕ} (hp : p.Prime)
    (hdvd : p ∣ 2 ^ (2 ^ n) + 1) : 2 ^ (n + 1) ∣ p - 1 := by
  have := Fact.mk hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    have : (2:ℕ) ∣ 2 ^ (2 ^ n) := dvd_pow_self 2 (pow_pos two_pos n).ne'
    omega
  have hneg : (2 : ZMod p) ^ (2 ^ n) = -1 := by
    have h0 : ((2 ^ (2 ^ n) + 1 : ℕ) : ZMod p) = 0 :=
      (CharP.cast_eq_zero_iff (ZMod p) p _).mpr hdvd
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hne : (-1 : ZMod p) ≠ 1 := by
    intro h
    have h3 : ((2:ℕ) : ZMod p) = 0 := by
      have h2 : (1:ZMod p) + 1 = 0 := by
        calc (1:ZMod p) + 1 = -1 + 1 := by rw [h]
        _ = 0 := neg_add_cancel 1
      push_cast
      rw [one_add_one_eq_two] at h2
      exact h2
    rw [CharP.cast_eq_zero_iff (ZMod p) p] at h3
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h3)
  have hord : orderOf (2 : ZMod p) = 2 ^ (n + 1) := by
    apply orderOf_eq_prime_pow
    · rw [hneg]; exact hne
    · rw [pow_succ, pow_mul, hneg]; norm_num
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    rw [h, zero_pow (pow_pos two_pos n).ne'] at hneg
    have h1 : (1 : ZMod p) = 0 := neg_eq_zero.mp hneg.symm
    exact one_ne_zero h1
  rw [← hord]
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h2ne)

theorem main : Hypothesis → Result := by
  intro H m hm
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have hsub : k + 2 - 2 = k := by omega
  rw [hsub]
  have hnp : ¬ (2 ^ (2 ^ (k + 1)) + 1).Prime := H (k + 1) (by omega)
  have hN1 : 2 ^ (2 ^ (k + 1)) + 1 ≠ 1 := by
    have : 0 < 2 ^ (2 ^ (k + 1)) := by positivity
    omega
  have hp : (2 ^ (2 ^ (k + 1)) + 1).minFac.Prime := Nat.minFac_prime hN1
  have hdvd := Nat.minFac_dvd (2 ^ (2 ^ (k + 1)) + 1)
  have hsq := Nat.minFac_sq_le_self
    (by positivity : 0 < 2 ^ (2 ^ (k + 1)) + 1) hnp
  have hcong : 2 ^ (k + 2) ∣ (2 ^ (2 ^ (k + 1)) + 1).minFac - 1 := by
    have h := two_pow_dvd_of_dvd_fermat hp hdvd
    rwa [show k + 1 + 1 = k + 2 by ring] at h
  have hA : 2 ^ (2 ^ (k + 1)) = (2 ^ (2 ^ k)) ^ 2 := by
    rw [← pow_mul, pow_succ]
  have hA4 : 4 ≤ 2 ^ (2 ^ k) := by
    have h2k : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ (2 ^ k) := Nat.pow_le_pow_right (by norm_num) h2k
  have hAeven : 2 ∣ 2 ^ (2 ^ k) := dvd_pow_self 2 (pow_pos two_pos k).ne'
  generalize (2 ^ (2 ^ (k + 1)) + 1).minFac = p at hp hsq hcong
  rw [hA] at hsq
  generalize 2 ^ (2 ^ k) = A at hsq hA4 hAeven ⊢
  refine ⟨p, hp, ((Nat.modEq_iff_dvd' hp.one_le).mpr hcong).symm, ?_⟩
  rcases Nat.lt_or_ge p A with hlt | hge
  · exact hlt
  · exfalso
    rcases Nat.eq_or_lt_of_le hge with heq | hgt
    · subst heq
      have h2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hAeven
      omega
    · have hmul : (A + 1) * (A + 1) ≤ p * p := Nat.mul_le_mul hgt hgt
      nlinarith [hmul, hsq]
