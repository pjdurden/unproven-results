-- @@ Hyp
/-- F4 is the last Fermat prime: `2^(2^n) + 1` is composite for every `n > 4`.
Since `2^(2^n) + 1 > 1`, being composite is the same as not being prime. -/
def Hypothesis : Prop :=
  ∀ n : ℕ, 4 < n → ¬ Nat.Prime (2 ^ (2 ^ n) + 1)

-- @@ Stmt
/-- `2 ^ k + 1` is composite for every exponent `k > 16` (so `65537` is the largest
prime of the form `2 ^ k + 1`), and hence every prime `p > 65537` has an odd prime
dividing `p - 1`. -/
def Result : Prop :=
  (∀ k : ℕ, 16 < k → ¬ Nat.Prime (2 ^ k + 1)) ∧
  (∀ p : ℕ, Nat.Prime p → 65537 < p → ∃ q : ℕ, Nat.Prime q ∧ q ≠ 2 ∧ q ∣ p - 1)

-- @@ Proof
/-- Every nonzero natural number is a power of two times an odd number. -/
lemma odd_split : ∀ k : ℕ, k ≠ 0 → ∃ n m : ℕ, Odd m ∧ k = 2 ^ n * m := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    rcases Nat.even_or_odd k with he | ho
    · obtain ⟨j, hj⟩ := he
      have hj0 : j ≠ 0 := by omega
      obtain ⟨n, m, hm, hkm⟩ := ih j (by omega) hj0
      refine ⟨n + 1, m, hm, ?_⟩
      rw [hj, hkm]; ring
    · exact ⟨0, k, ho, by rw [pow_zero, one_mul]⟩

/-- If `2 ^ k + 1` is prime (and `k ≠ 0`), the exponent `k` is a power of two. -/
lemma exp_pow_two {k : ℕ} (hk : k ≠ 0) (h : Nat.Prime (2 ^ k + 1)) :
    ∃ n : ℕ, k = 2 ^ n := by
  obtain ⟨n, m, hm, rfl⟩ := odd_split k hk
  refine ⟨n, ?_⟩
  by_contra hne
  have hm1 : m ≠ 1 := by
    rintro rfl
    exact hne (mul_one _)
  have hm3 : 3 ≤ m := by
    have := Nat.odd_iff.mp hm
    omega
  have hpos : 0 < 2 ^ n := by positivity
  have hone : 1 ≤ 2 ^ n := hpos
  have hx1 : 1 < 2 ^ (2 ^ n) := by
    calc 1 < 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (2 ^ n) := Nat.pow_le_pow_right (by norm_num) hone
  have hdvd0 : (2 ^ (2 ^ n) + 1 : ℕ) ∣ (2 ^ (2 ^ n)) ^ m + 1 ^ m := by
    apply Odd.nat_add_dvd_pow_add_pow
    exact hm
  have hdvd : (2 ^ (2 ^ n) + 1 : ℕ) ∣ 2 ^ (2 ^ n * m) + 1 := by
    rw [pow_mul]
    simpa using hdvd0
  rcases h.eq_one_or_self_of_dvd _ hdvd with h1 | h2
  · omega
  · have heq : (2 : ℕ) ^ (2 ^ n) = 2 ^ (2 ^ n * m) := by omega
    have hexp : 2 ^ n = 2 ^ n * m := Nat.pow_right_injective (le_refl 2) heq
    have hexp' : 2 ^ n * 1 = 2 ^ n * m := by rw [mul_one]; exact hexp
    have hm' : 1 = m := Nat.eq_of_mul_eq_mul_left hpos hexp'
    omega

/-- A nonzero number all of whose prime factors equal `2` is a power of `2`. -/
lemma pow_two_of_all_prime_factors_two :
    ∀ m : ℕ, m ≠ 0 → (∀ q : ℕ, Nat.Prime q → q ∣ m → q = 2) → ∃ k : ℕ, m = 2 ^ k := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm h
    rcases eq_or_ne m 1 with rfl | h1
    · exact ⟨0, by norm_num⟩
    · obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd h1
      have hq2 : q = 2 := h q hq hqd
      subst hq2
      obtain ⟨j, hj⟩ := hqd
      have hj0 : j ≠ 0 := by
        rintro rfl
        exact hm (by simpa using hj)
      have hjlt : j < m := by omega
      have hsub : ∀ r : ℕ, Nat.Prime r → r ∣ j → r = 2 := by
        intro r hr hrd
        refine h r hr ?_
        rw [hj]
        exact hrd.mul_left 2
      obtain ⟨k, hkj⟩ := ih j hjlt hj0 hsub
      refine ⟨k + 1, ?_⟩
      rw [hj, hkj]; ring

/-- First half of the Result. -/
lemma part1 (H : Hypothesis) (k : ℕ) (hk : 16 < k) : ¬ Nat.Prime (2 ^ k + 1) := by
  intro hp
  obtain ⟨n, rfl⟩ := exp_pow_two (by omega) hp
  have hn : 4 < n := by
    by_contra hcon
    push_neg at hcon
    have hle : (2 : ℕ) ^ n ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) hcon
    rw [show (2 : ℕ) ^ 4 = 16 from by norm_num] at hle
    omega
  exact H n hn hp

/-- Second half of the Result. -/
lemma part2 (H : Hypothesis) (p : ℕ) (hp : Nat.Prime p) (hlt : 65537 < p) :
    ∃ q : ℕ, Nat.Prime q ∧ q ≠ 2 ∧ q ∣ p - 1 := by
  by_contra hcon
  push_neg at hcon
  have h1 : p - 1 ≠ 0 := by omega
  have hall : ∀ q : ℕ, Nat.Prime q → q ∣ p - 1 → q = 2 := by
    intro q hq hqd
    by_contra hq2
    exact hcon q hq hq2 hqd
  obtain ⟨k, hk⟩ := pow_two_of_all_prime_factors_two (p - 1) h1 hall
  have hp' : p = 2 ^ k + 1 := by rw [← hk]; omega
  have hk16 : 16 < k := by
    by_contra hcon2
    push_neg at hcon2
    have hle : (2 : ℕ) ^ k ≤ 2 ^ 16 := Nat.pow_le_pow_right (by norm_num) hcon2
    have h65 : (2 : ℕ) ^ 16 = 65536 := by norm_num
    have hsmall : p - 1 ≤ 65536 := by rw [hk, ← h65]; exact hle
    omega
  rw [hp'] at hp
  exact part1 H k hk16 hp

theorem main : Hypothesis → Result := by
  intro H
  exact ⟨part1 H, part2 H⟩

theorem reverse : Result → Hypothesis := by
  intro hR n hn
  apply hR.1
  calc 16 < 2 ^ 5 := by norm_num
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega : 5 ≤ n)
