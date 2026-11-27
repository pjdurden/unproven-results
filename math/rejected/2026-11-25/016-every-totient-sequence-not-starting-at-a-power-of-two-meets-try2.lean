-- @@ Hyp
/-- F4 is the last Fermat prime: `2^(2^n) + 1` is composite for every `n > 4`.
Since `2^(2^n) + 1 > 1`, being composite is the same as not being prime. -/
def Hypothesis : Prop :=
  ∀ n : ℕ, 4 < n → ¬ Nat.Prime (2 ^ (2 ^ n) + 1)

-- @@ Stmt
/-- For every positive `n` that is not a power of two, some iterate `φ^[k] n` of Euler's
totient, with `3 * 2 ^ k ≤ n`, shares a factor with `2 ^ 32 - 1 = 3 * 5 * 17 * 257 * 65537`. -/
def Result : Prop :=
  ∀ n : ℕ, 0 < n → (∀ m : ℕ, n ≠ 2 ^ m) →
    ∃ k : ℕ, 3 * 2 ^ k ≤ n ∧ ¬ Nat.Coprime (Nat.totient^[k] n) (2 ^ 32 - 1)

-- @@ Proof
lemma pow_or_odd (n : ℕ) : 0 < n →
    (∃ k : ℕ, n = 2 ^ k) ∨ ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases h1 : n = 1
    · left
      exact ⟨0, by simp [h1]⟩
    · obtain ⟨q, hq, hqn⟩ := Nat.exists_prime_and_dvd h1
      by_cases h2 : q = 2
      · rw [h2] at hqn
        obtain ⟨m, hm⟩ := hqn
        rcases ih m (by omega) (by omega) with ⟨k, hk⟩ | ⟨r, hr, hr2, hrm⟩
        · exact Or.inl ⟨k + 1, by rw [hm, hk]; ring⟩
        · refine Or.inr ⟨r, hr, hr2, ?_⟩
          rw [hm]
          exact Dvd.dvd.mul_left hrm 2
      · exact Or.inr ⟨q, hq, h2, hqn⟩

lemma fermat_exp (m : ℕ) (hm : m ≠ 0) (hp : Nat.Prime (2 ^ m + 1)) :
    ∃ j : ℕ, m = 2 ^ j := by
  rcases pow_or_odd m (Nat.pos_of_ne_zero hm) with h | ⟨q, hq, hq2, hqm⟩
  · exact h
  · exfalso
    obtain ⟨c, rfl⟩ := hqm
    have hodd : Odd q := hq.odd_of_ne_two hq2
    have hc : 0 < c := by
      apply Nat.pos_of_ne_zero
      intro h0
      apply hm
      rw [h0, mul_zero]
    have hclt : c < q * c := by
      have h2 : 2 * c ≤ q * c := Nat.mul_le_mul_right c hq.two_le
      linarith
    have hd : 2 ^ c + 1 ∣ 2 ^ (q * c) + 1 := by
      have h := Odd.nat_add_dvd_pow_add_pow (2 ^ c) 1 hodd
      rw [one_pow, ← pow_mul, mul_comm c q] at h
      exact h
    have hlt : 2 ^ c < 2 ^ (q * c) := Nat.pow_lt_pow_right (by norm_num) hclt
    rcases (Nat.dvd_prime hp).1 hd with h | h
    · have hpos : (0 : ℕ) < 2 ^ c := by positivity
      omega
    · exact absurd h (ne_of_lt (Nat.succ_lt_succ hlt))

lemma seed (H : Hypothesis) (p m : ℕ) (hp : p.Prime) (h2 : p ≠ 2)
    (hm : p - 1 = 2 ^ m) : p ∣ 2 ^ 32 - 1 := by
  have hp' : p = 2 ^ m + 1 := by
    have := hp.two_le
    omega
  clear hm
  subst hp'
  have hm0 : m ≠ 0 := by
    intro h0
    apply h2
    rw [h0]
    norm_num
  obtain ⟨j, hj'⟩ := fermat_exp m hm0 hp
  have hj : j ≤ 4 := by
    by_contra hc
    rw [hj'] at hp
    exact H j (by omega) hp
  rw [hj']
  clear hj' hp h2 hm0
  interval_cases j <;> norm_num

lemma key (H : Hypothesis) (p : ℕ) : p.Prime → p ≠ 2 → ∀ n : ℕ, p ∣ n →
    ∃ k : ℕ, 3 * 2 ^ k ≤ p ∧ ¬ Nat.Coprime (Nat.totient^[k] n) (2 ^ 32 - 1) := by
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    intro hp h2 n hpn
    have htwo := hp.two_le
    rcases pow_or_odd (p - 1) (by omega) with ⟨m, hm⟩ | ⟨q, hq, hq2, hqd⟩
    · refine ⟨0, ?_, ?_⟩
      · rw [pow_zero]
        omega
      · show ¬ Nat.Coprime n (2 ^ 32 - 1)
        intro hc
        have hg : p ∣ Nat.gcd n (2 ^ 32 - 1) := Nat.dvd_gcd hpn (seed H p m hp h2 hm)
        rw [Nat.Coprime.gcd_eq_one hc] at hg
        exact hp.one_lt.ne' (Nat.dvd_one.1 hg)
    · have hphi : q ∣ Nat.totient n := by
        have h := Nat.totient_dvd_of_dvd hpn
        rw [Nat.totient_prime hp] at h
        exact hqd.trans h
      have hle : 2 * q + 1 ≤ p := by
        obtain ⟨c, hc⟩ := hqd
        obtain ⟨a, ha⟩ := hp.odd_of_ne_two h2
        obtain ⟨b, hb⟩ := hq.odd_of_ne_two hq2
        have hc2 : 2 ≤ c := by
          by_contra hlt
          have h01 : c = 0 ∨ c = 1 := by omega
          rcases h01 with h0 | h1
          · rw [h0, mul_zero] at hc
            omega
          · rw [h1, mul_one] at hc
            omega
        have hmul : q * 2 ≤ q * c := Nat.mul_le_mul_left q hc2
        rw [← hc] at hmul
        omega
      obtain ⟨k, hk, hk'⟩ := ih q (by omega) hq hq2 (Nat.totient n) hphi
      refine ⟨k + 1, ?_, ?_⟩
      · have hs : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
        rw [hs]
        omega
      · rw [Function.iterate_succ_apply]
        exact hk'

theorem main : Hypothesis → Result := by
  intro H n hn hpow
  rcases pow_or_odd n hn with ⟨k, hk⟩ | ⟨p, hp, h2, hd⟩
  · exact absurd hk (hpow k)
  · obtain ⟨k, hk, hk'⟩ := key H p hp h2 n hd
    exact ⟨k, hk.trans (Nat.le_of_dvd hn hd), hk'⟩

lemma iter_pow (k : ℕ) : ∀ e : ℕ, ∃ f : ℕ, Nat.totient^[k] (2 ^ e) = 2 ^ f := by
  induction k with
  | zero =>
    intro e
    exact ⟨e, rfl⟩
  | succ k ih =>
    intro e
    rw [Function.iterate_succ_apply]
    cases e with
    | zero =>
      have h := ih 0
      rw [pow_zero] at h
      rw [pow_zero, Nat.totient_one]
      exact h
    | succ e =>
      rw [Nat.totient_prime_pow_succ Nat.prime_two]
      show ∃ f : ℕ, Nat.totient^[k] (2 ^ e * 1) = 2 ^ f
      rw [mul_one]
      exact ih e

theorem reverse : Result → Hypothesis := by
  intro R n hn hp
  have hnot : ∀ m : ℕ, 2 ^ (2 ^ n) + 1 ≠ 2 ^ m := by
    intro m hm
    have hpos : (0 : ℕ) < 2 ^ (2 ^ n) := by positivity
    have hne : (2 : ℕ) ^ n ≠ 0 := by positivity
    have hev : (2 : ℕ) ∣ 2 ^ (2 ^ n) := dvd_pow_self 2 hne
    cases m with
    | zero =>
      rw [pow_zero] at hm
      omega
    | succ m =>
      have hs : (2 : ℕ) ∣ 2 ^ (m + 1) := dvd_pow_self 2 (Nat.succ_ne_zero m)
      rw [← hm] at hs
      omega
  obtain ⟨k, _, hk⟩ := R (2 ^ (2 ^ n) + 1) (Nat.succ_pos _) hnot
  cases k with
  | zero =>
    apply hk
    show Nat.Coprime (2 ^ (2 ^ n) + 1) (2 ^ 32 - 1)
    refine (Nat.Prime.coprime_iff_not_dvd hp).2 ?_
    intro hd
    have hl := Nat.le_of_dvd (by norm_num) hd
    have h32 : 32 ≤ 2 ^ n := by
      calc 32 = 2 ^ 5 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hbig : 2 ^ 32 ≤ 2 ^ (2 ^ n) := Nat.pow_le_pow_right (by norm_num) h32
    have h5 : 2 ^ 32 - 1 < 2 ^ (2 ^ n) + 1 :=
      lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_succ_of_le hbig)
    exact absurd hl (not_le.2 h5)
  | succ k =>
    apply hk
    rw [Function.iterate_succ_apply, Nat.totient_prime hp, Nat.add_sub_cancel]
    obtain ⟨f, hf⟩ := iter_pow k (2 ^ n)
    rw [hf]
    exact Nat.Coprime.pow_left f (by norm_num)
