-- @@ Hyp
/-- F4 is the last Fermat prime: `2^(2^n) + 1` is composite for every `n > 4`.
Since `2^(2^n) + 1 > 1`, being composite is the same as not being prime. -/
def Hypothesis : Prop :=
  ∀ n : ℕ, 4 < n → ¬ Nat.Prime (2 ^ (2 ^ n) + 1)

-- @@ Stmt
/-- For every prime `p > 65537` some quadratic non-residue mod `p` has
multiplicative order at most `(p - 1) / 3`. -/
def Result : Prop :=
  ∀ p : ℕ, Nat.Prime p → 65537 < p →
    ∃ a : ZMod p, ¬ IsSquare a ∧ 3 * orderOf a ≤ p - 1

-- @@ Proof
theorem two_pow_mul_odd_decomp : ∀ n : ℕ, n ≠ 0 → ∃ k m : ℕ, Odd m ∧ n = 2 ^ k * m := by
  intro n
  induction' n using Nat.strong_induction_on with n ih
  intro hn
  rcases Nat.even_or_odd n with ⟨r, hr⟩ | hodd
  · obtain ⟨k, m, hm, hkm⟩ := ih r (by omega) (by omega)
    exact ⟨k + 1, m, hm, by rw [hr, hkm]; ring⟩
  · exact ⟨0, n, hodd, by simp⟩

theorem main : Hypothesis → Result := by
  intro H p hp hlt
  haveI : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  obtain ⟨k, m, hm, hkm⟩ := two_pow_mul_odd_decomp (p - 1) (by omega)
  -- the odd part of p - 1 is not 1
  have hm1 : m ≠ 1 := by
    rintro rfl
    rw [mul_one] at hkm
    have hpk : p = 2 ^ k + 1 := by
      have := hp.two_le
      omega
    have hk0 : k ≠ 0 := by
      rintro rfl
      rw [pow_zero] at hpk
      omega
    obtain ⟨j, hj⟩ := Nat.pow_of_pow_add_prime (by norm_num : 1 < 2) hk0
      (by rw [← hpk]; exact hp)
    have h4 : 4 < j := by
      by_contra hj4
      push_neg at hj4
      have hle : p ≤ 65537 := by
        rw [hpk, hj]
        interval_cases j <;> norm_num
      omega
    exact H j h4 (by rw [← hj, ← hpk]; exact hp)
  have hm3 : 3 ≤ m := by
    obtain ⟨t, ht⟩ := hm
    omega
  -- a non-square c
  obtain ⟨c, hc⟩ := FiniteField.exists_nonsquare (F := ZMod p)
    (by rw [ZMod.ringChar_zmod_n]; exact hp2)
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hc ⟨0, by simp⟩
  have hcne : c ^ (p / 2) ≠ 1 := fun h =>
    hc ((ZMod.euler_criterion (p := p) hc0).mpr h)
  have hcm1 : c ^ (p / 2) = -1 := by
    rcases ZMod.pow_div_two_eq_neg_one_or_one (p := p) hc0 with h | h
    · first
        | exact h
        | exact absurd h hcne
    · first
        | exact h
        | exact absurd h hcne
  -- c ^ m is a non-square
  have hnsq : ¬ IsSquare (c ^ m) := by
    intro hsq
    have hcm0 : c ^ m ≠ 0 := pow_ne_zero _ hc0
    have h1 := (ZMod.euler_criterion (p := p) hcm0).mp hsq
    rw [← pow_mul, Nat.mul_comm, pow_mul, hcm1, hm.neg_one_pow] at h1
    exact hcne (hcm1.trans h1)
  -- its order divides 2 ^ k
  have hpow : (c ^ m) ^ (2 ^ k) = 1 := by
    rw [← pow_mul, Nat.mul_comm, ← hkm]
    exact ZMod.pow_card_sub_one_eq_one hc0
  have hord : orderOf (c ^ m) ≤ 2 ^ k :=
    Nat.le_of_dvd (by positivity) (orderOf_dvd_of_pow_eq_one hpow)
  refine ⟨c ^ m, hnsq, ?_⟩
  calc 3 * orderOf (c ^ m) ≤ m * 2 ^ k := Nat.mul_le_mul hm3 hord
    _ = p - 1 := by rw [Nat.mul_comm]; exact hkm.symm
