-- @@ Hyp
/-- F4 is the last Fermat prime: `2^(2^n) + 1` is composite for every `n > 4`.
Since `2^(2^n) + 1 > 1`, being composite is the same as not being prime. -/
def Hypothesis : Prop :=
  ∀ n : ℕ, 4 < n → ¬ Nat.Prime (2 ^ (2 ^ n) + 1)

-- @@ Stmt
/-- For every `n > 4` and every natural number `a`, the Fermat number `2^(2^n) + 1`
does not divide `a^(2^(2^n - 1)) + 1`: no base passes Pépin's `-1` test. -/
def Result : Prop :=
  ∀ n : ℕ, 4 < n → ∀ a : ℕ, ¬ (2 ^ (2 ^ n) + 1 ∣ a ^ (2 ^ (2 ^ n - 1)) + 1)

-- @@ Proof
lemma prime_of_witness (k : ℕ) (hk : 1 ≤ k) (a : ℕ)
    (hdvd : 2 ^ k + 1 ∣ a ^ (2 ^ (k - 1)) + 1) : Nat.Prime (2 ^ k + 1) := by
  obtain ⟨p, hp⟩ : ∃ p, p = 2 ^ k + 1 := ⟨_, rfl⟩
  rw [← hp] at hdvd ⊢
  have hsplit : (2:ℕ) ^ k = 2 ^ (k - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel hk]
  have hp1 : p - 1 = 2 ^ k := by rw [hp, Nat.add_sub_cancel]
  have hp3 : 2 < p := by
    have h := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hk
    rw [pow_one] at h
    rw [hp]; exact Nat.lt_succ_of_le h
  have hcast : (a : ZMod p) ^ (2 ^ (k - 1)) = -1 := by
    have h0 : ((a ^ (2 ^ (k - 1)) + 1 : ℕ) : ZMod p) = 0 :=
      (CharP.cast_eq_zero_iff (ZMod p) p _).mpr hdvd
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hne : (-1 : ZMod p) ≠ 1 := by
    intro h
    have h2 : ((2 : ℕ) : ZMod p) = 0 := by
      push_cast; linear_combination -h
    rw [CharP.cast_eq_zero_iff (ZMod p) p] at h2
    exact absurd (Nat.le_of_dvd (by norm_num) h2) (not_le.mpr hp3)
  refine lucas_primality p (a : ZMod p) ?_ ?_
  · rw [hp1, hsplit, pow_mul, hcast]; norm_num
  · intro q hq hqd
    rw [hp1] at hqd ⊢
    have hq2 : q = 2 :=
      (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hqd)
    subst hq2
    rw [hsplit, Nat.mul_div_cancel _ (by norm_num : 0 < 2), hcast]
    exact hne

theorem main : Hypothesis → Result := by
  intro h n hn a hdvd
  exact h n hn (prime_of_witness (2 ^ n) Nat.one_le_two_pow a hdvd)

theorem reverse : Result → Hypothesis := by
  intro hR n hn hprime
  have hk : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have := Fact.mk hprime
  have : NeZero (2 ^ (2 ^ n) + 1) := ⟨Nat.succ_ne_zero _⟩
  have hsplit : (2:ℕ) ^ (2 ^ n) = 2 ^ (2 ^ n - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel hk]
  have hch : ringChar (ZMod (2 ^ (2 ^ n) + 1)) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    have h := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hk
    rw [pow_one] at h
    exact (Nat.lt_succ_of_le h).ne'
  obtain ⟨y, hy⟩ := FiniteField.exists_nonsquare hch
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact hy ⟨0, by simp⟩
  have hpow : y ^ ((2 ^ (2 ^ n) + 1) / 2) = -1 := by
    rcases ZMod.pow_div_two_eq_neg_one_or_one (p := 2 ^ (2 ^ n) + 1) hy0 with h | h <;>
      first
        | exact h
        | exact absurd ((ZMod.euler_criterion (p := 2 ^ (2 ^ n) + 1) hy0).mpr h) hy
  have hdiv : (2 ^ (2 ^ n) + 1) / 2 = 2 ^ (2 ^ n - 1) := by
    rw [hsplit]
    generalize 2 ^ (2 ^ n - 1) = m
    omega
  have hyv : ((y.val : ℕ) : ZMod (2 ^ (2 ^ n) + 1)) = y := by
    first
      | exact ZMod.natCast_zmod_val y
      | simp
  refine hR n hn y.val ?_
  apply (CharP.cast_eq_zero_iff (ZMod (2 ^ (2 ^ n) + 1)) (2 ^ (2 ^ n) + 1) _).mp
  rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one, hyv, ← hdiv, hpow]
  ring
