-- @@ Hyp
/-- F4 is the last Fermat prime: `2^(2^n) + 1` is composite for every `n > 4`.
Since `2^(2^n) + 1 > 1`, being composite is the same as not being prime. -/
def Hypothesis : Prop :=
  ∀ n : ℕ, 4 < n → ¬ Nat.Prime (2 ^ (2 ^ n) + 1)

-- @@ Stmt
/-- For every `n ≥ 5`, no residue `a` modulo `F_n = 2^(2^n)+1` satisfies
`a^((F_n - 1)/2) = -1`: Pépin/Proth witnesses never exist beyond `F_4`. -/
def Result : Prop :=
  ∀ n : ℕ, 4 < n → ∀ a : ZMod (2 ^ (2 ^ n) + 1), a ^ (2 ^ (2 ^ n - 1)) ≠ -1

-- @@ Proof
theorem fermat_witness_prime (k : ℕ) (hk : 0 < k) (a : ZMod (2 ^ k + 1))
    (ha : a ^ (2 ^ (k - 1)) = -1) : Nat.Prime (2 ^ k + 1) := by
  have hpos : 0 < 2 ^ k := pow_pos (by norm_num) k
  have hgt : 1 < 2 ^ k + 1 := by linarith
  have hN1 : 2 ^ k + 1 ≠ 1 := hgt.ne'
  have hqp : (Nat.minFac (2 ^ k + 1)).Prime := Nat.minFac_prime hN1
  have hqd : Nat.minFac (2 ^ k + 1) ∣ 2 ^ k + 1 := Nat.minFac_dvd _
  have hqle : Nat.minFac (2 ^ k + 1) ≤ 2 ^ k + 1 := Nat.minFac_le (by linarith)
  generalize hq : Nat.minFac (2 ^ k + 1) = q at hqp hqd hqle
  have hq2 : q ≠ 2 := by
    rintro rfl
    have h1 : 2 ∣ 2 ^ k := dvd_pow_self 2 hk.ne'
    have h2 : 2 ∣ 1 := (Nat.dvd_add_right h1).mp hqd
    exact absurd h2 (by norm_num)
  haveI : Fact q.Prime := ⟨hqp⟩
  have hb : (ZMod.castHom hqd (ZMod q) a) ^ (2 ^ (k - 1)) = -1 := by
    rw [show (ZMod.castHom hqd (ZMod q) a) ^ (2 ^ (k - 1))
          = ZMod.castHom hqd (ZMod q) (a ^ (2 ^ (k - 1))) from (map_pow _ _ _).symm,
      ha, map_neg, map_one]
  generalize ZMod.castHom hqd (ZMod q) a = b at hb
  have hneg : (-1 : ZMod q) ≠ 1 := by
    intro h
    have h2 : (2 : ZMod q) = 0 := by
      calc (2 : ZMod q) = 1 + 1 := one_add_one_eq_two.symm
        _ = -1 + 1 := by rw [h]
        _ = 0 := by ring
    have h3 : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h2
    have h4 : q ∣ 2 := (CharP.cast_eq_zero_iff (ZMod q) q 2).mp h3
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp h4)
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [zero_pow (pow_pos (by norm_num : (0 : ℕ) < 2) _).ne'] at hb
    exact one_ne_zero (neg_eq_zero.mp hb.symm)
  have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have hfin : b ^ (2 ^ (k - 1 + 1)) = 1 := by
    have h22 : 2 ^ (k - 1 + 1) = 2 ^ (k - 1) * 2 := pow_succ 2 (k - 1)
    rw [h22, pow_mul, hb]
    norm_num
  have hnot : ¬ b ^ (2 ^ (k - 1)) = 1 := by
    rw [hb]
    exact hneg
  have hord : orderOf b = 2 ^ (k - 1 + 1) := orderOf_eq_prime_pow hnot hfin
  rw [hk1] at hord
  have hdvd : 2 ^ k ∣ q - 1 := by
    rw [← hord]
    exact ZMod.orderOf_dvd_card_sub_one hb0
  have hq1 : 2 ≤ q := hqp.two_le
  have hle : 2 ^ k ≤ q - 1 := Nat.le_of_dvd (by omega) hdvd
  have hqeq : q = 2 ^ k + 1 := by omega
  rw [hqeq] at hqp
  exact hqp

theorem main : Hypothesis → Result := by
  intro hH n hn a ha
  exact hH n hn (fermat_witness_prime (2 ^ n) (pow_pos (by norm_num) n) a ha)
