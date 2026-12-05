-- @@ Hyp
/-- F4 is the last Fermat prime: `2^(2^n) + 1` is composite for every `n > 4`.
Since `2^(2^n) + 1 > 1`, being composite is the same as not being prime. -/
def Hypothesis : Prop :=
  ∀ n : ℕ, 4 < n → ¬ Nat.Prime (2 ^ (2 ^ n) + 1)

-- @@ Stmt
/-- For every prime `p > 65537` there is a unit mod `p` that is a quadratic
non-residue but not a primitive root. -/
def Result : Prop :=
  ∀ p : ℕ, Nat.Prime p → 65537 < p →
    ∃ a : (ZMod p)ˣ, ¬ IsSquare a ∧ orderOf a ≠ p - 1

-- @@ Proof
open Nat in
lemma odd_part (hH : Hypothesis) (p : ℕ) (hp : p.Prime) (hlt : 65537 < p) :
    ∃ m : ℕ, Odd m ∧ 1 < m ∧ m ∣ p - 1 := by
  have hne : p - 1 ≠ 0 := by omega
  obtain ⟨k, m, hm, hpk⟩ := exists_eq_two_pow_mul_odd hne
  refine ⟨m, hm, ?_, ⟨2 ^ k, by rw [hpk, mul_comm]⟩⟩
  by_contra h1
  have hm1 : m = 1 := by
    obtain ⟨j, hj⟩ := hm
    omega
  subst hm1
  rw [mul_one] at hpk
  have hpeq : p = 2 ^ k + 1 := by omega
  have hk : k ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hpeq
    omega
  have hprime : (2 ^ k + 1).Prime := hpeq ▸ hp
  obtain ⟨n, hn⟩ := pow_of_pow_add_prime (by norm_num) hk hprime
  subst hn
  by_cases h4 : 4 < n
  · exact hH n h4 hprime
  · have h5 : 2 ^ n ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h6 : 2 ^ (2 ^ n) ≤ 2 ^ (2 ^ 4) := Nat.pow_le_pow_right (by norm_num) h5
    have h16 : (2 : ℕ) ^ (2 ^ 4) = 65536 := by norm_num
    rw [hpeq] at hlt
    linarith

theorem main : Hypothesis → Result := by
  intro hH p hp hlt
  haveI := Fact.mk hp
  obtain ⟨m, hmodd, hm1, hmdvd⟩ := odd_part hH p hp hlt
  have hcard : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units p]
  obtain ⟨g, hg⟩ : ∃ g : (ZMod p)ˣ, orderOf g = Nat.card (ZMod p)ˣ :=
    IsCyclic.exists_ofOrder_eq_natCard
  rw [hcard] at hg
  obtain ⟨h, hh⟩ : ∃ h, p - 1 = 2 * h := by
    rcases Nat.Prime.eq_two_or_odd hp with h2 | h2
    · omega
    · exact ⟨(p - 1) / 2, by omega⟩
  refine ⟨g ^ m, ?_, ?_⟩
  · rintro ⟨r, hr⟩
    have h1 : (g ^ m) ^ h = 1 := by
      rw [hr, ← sq, ← pow_mul, ← hh, ← hcard]
      exact pow_card_eq_one'
    rw [← pow_mul] at h1
    have h2 := orderOf_dvd_of_pow_eq_one h1
    rw [hg, hh] at h2
    have hpos : 0 < h := by omega
    have h3 : 2 ∣ m := (Nat.mul_dvd_mul_iff_right hpos).mp h2
    obtain ⟨c, hc⟩ := h3
    obtain ⟨j, hj⟩ := hmodd
    omega
  · intro hord
    obtain ⟨c, hc⟩ := hmdvd
    have hpow : (g ^ m) ^ c = 1 := by
      rw [← pow_mul, ← hc, ← hg]
      exact pow_orderOf_eq_one g
    have hdvd := orderOf_dvd_of_pow_eq_one hpow
    rw [hord] at hdvd
    have hcpos : 0 < c := by
      rcases Nat.eq_zero_or_pos c with h0 | h0
      · rw [h0, mul_zero] at hc
        omega
      · exact h0
    have hle := Nat.le_of_dvd hcpos hdvd
    rw [hc] at hle
    nlinarith
