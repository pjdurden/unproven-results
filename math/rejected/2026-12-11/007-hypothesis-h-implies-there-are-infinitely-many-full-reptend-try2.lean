-- @@ Hyp
/-- Schinzel's Hypothesis H: take a finite set `S` of integer polynomials. Suppose each one is
irreducible in `ℤ[X]` and has a positive leading coefficient. Suppose also that the product of
the polynomials has no fixed prime divisor, meaning that for every prime `p` some integer `n`
gives a value of the product that `p` does not divide. Then there are infinitely many natural
numbers `n` at which every `f ∈ S` takes a positive prime value. -/
def Hypothesis : Prop :=
  ∀ S : Finset (Polynomial ℤ),
    (∀ f ∈ S, Irreducible f ∧ 0 < f.leadingCoeff) →
    (∀ p : ℕ, p.Prime → ∃ n : ℤ, ¬ ((p : ℤ) ∣ (∏ f ∈ S, f).eval n)) →
    Set.Infinite {n : ℕ | ∀ f ∈ S, 0 < f.eval (n : ℤ) ∧ Prime (f.eval (n : ℤ))}

-- @@ Stmt
/-- `p` is a full reptend prime: `p` is prime and `10` has multiplicative order `p - 1`
modulo `p`, i.e. the decimal expansion of `1/p` has the maximal period `p - 1`. -/
def FullReptend (p : ℕ) : Prop := p.Prime ∧ orderOf (10 : ZMod p) = p - 1

/-- There are infinitely many full reptend primes. -/
def Result : Prop := Set.Infinite {p : ℕ | FullReptend p}

-- @@ Proof
theorem lin_good (a b : ℤ) (ha : 0 < a) (hab : ∃ u v : ℤ, u * a + v * b = 1) :
    Irreducible (Polynomial.C a * Polynomial.X + Polynomial.C b) ∧
      0 < (Polynomial.C a * Polynomial.X + Polynomial.C b).leadingCoeff := by
  refine ⟨?_, by rw [Polynomial.leadingCoeff_linear ha.ne']; exact ha⟩
  have hprim : (Polynomial.C a * Polynomial.X + Polynomial.C b).IsPrimitive := by
    intro r hr
    obtain ⟨g, hg⟩ := hr
    have h0 := congrArg (Polynomial.eval 0) hg
    have h1 := congrArg (Polynomial.eval 1) hg
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X] at h0 h1
    obtain ⟨u, v, huv⟩ := hab
    have key : u * a + v * b = r * (u * Polynomial.eval 1 g + (v - u) * Polynomial.eval 0 g) := by
      linear_combination u * h1 + (v - u) * h0
    rw [huv] at key
    exact isUnit_of_dvd_one ⟨_, key⟩
  rw [Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim]
  apply Polynomial.irreducible_of_degree_eq_one
  first
    | (rw [Polynomial.degree_map_eq_of_injective (Int.castRingHom ℚ).injective_int]; exact Polynomial.degree_linear ha.ne')
    | (simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, eq_intCast]; exact Polynomial.degree_linear (by exact_mod_cast ha.ne'))

theorem two_not_sq_mod5 : ∀ r : ZMod 5, r * r ≠ 2 := by
  first
    | decide
    | (intro r; fin_cases r <;> decide)

theorem ten_primroot (P q : ℕ) (hP : P.Prime) (hq : q.Prime) (hPq : P = 2 * q + 1)
    (h8 : P % 8 = 7) (h5 : P % 5 = 2) : orderOf (10 : ZMod P) = P - 1 := by
  have := Fact.mk hP
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hP7 : 7 ≤ P := by omega
  have hne : ∀ n : ℕ, 0 < n → n < P → ((n : ℕ) : ZMod P) ≠ 0 := by
    intro n hn hnP hc
    rw [CharP.cast_eq_zero_iff (ZMod P) P] at hc
    have := Nat.le_of_dvd hn hc
    omega
  have h2ne : (2 : ZMod P) ≠ 0 := by
    have := hne 2 (by norm_num) (by omega)
    exact_mod_cast this
  have h5ne : (5 : ZMod P) ≠ 0 := by
    have := hne 5 (by norm_num) (by omega)
    exact_mod_cast this
  have hsq2 : IsSquare (2 : ZMod P) :=
    (ZMod.exists_sq_eq_two_iff (p := P) (by omega)).mpr (Or.inr h8)
  have hns5 : ¬ IsSquare (5 : ZMod P) := by
    intro h
    have h' : IsSquare ((5 : ℕ) : ZMod P) := by exact_mod_cast h
    have key := (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := 5) (q := P)
      (by norm_num) (by omega)).mpr h'
    have hcast : ((P : ℕ) : ZMod 5) = ((2 : ℕ) : ZMod 5) := by
      first
        | (rw [ZMod.natCast_eq_natCast_iff']; omega)
        | (rw [← ZMod.natCast_mod P 5, h5])
    rw [hcast] at key
    obtain ⟨r, hr⟩ := key
    exact two_not_sq_mod5 r (by exact_mod_cast hr.symm)
  have h2pow : (2 : ZMod P) ^ (P / 2) = 1 := (ZMod.euler_criterion (p := P) h2ne).mp hsq2
  have h5pm : (5 : ZMod P) ^ (P / 2) = 1 ∨ (5 : ZMod P) ^ (P / 2) = -1 := by
    first
      | exact ZMod.pow_div_two_eq_neg_one_or_one (p := P) h5ne
      | exact (ZMod.pow_div_two_eq_neg_one_or_one (p := P) h5ne).symm
      | (apply mul_self_eq_one_iff.mp; rw [← pow_add, show P / 2 + P / 2 = P - 1 by omega]; exact ZMod.pow_card_sub_one_eq_one h5ne)
  have h5pow : (5 : ZMod P) ^ (P / 2) = -1 := by
    rcases h5pm with h | h
    · exact absurd ((ZMod.euler_criterion (p := P) h5ne).mpr h) hns5
    · exact h
  have h10pow : (10 : ZMod P) ^ q = -1 := by
    have hq2 : P / 2 = q := by omega
    have h10 : (10 : ZMod P) = 2 * 5 := by norm_num
    rw [h10, mul_pow, ← hq2, h2pow, h5pow, one_mul]
  have hneg : (-1 : ZMod P) ≠ 1 := by
    intro h
    have h2 : ((2 : ℕ) : ZMod P) = 0 := by
      push_cast
      linear_combination -h
    exact hne 2 (by norm_num) (by omega) h2
  have h10ne : (10 : ZMod P) ≠ -1 := by
    intro h
    have h11 : ((11 : ℕ) : ZMod P) = 0 := by
      push_cast
      linear_combination h
    rw [CharP.cast_eq_zero_iff (ZMod P) P] at h11
    have := (Nat.dvd_prime (by norm_num : Nat.Prime 11)).mp h11
    omega
  have hodd : Odd q := by
    refine ⟨q / 2, ?_⟩
    omega
  have hsq10 : (10 : ZMod P) ^ 2 ≠ 1 := by
    intro h2
    obtain ⟨m, hm⟩ := hodd
    apply h10ne
    rw [← h10pow, hm, pow_succ, pow_mul, h2, one_pow, one_mul]
  have hpow1 : (10 : ZMod P) ^ (2 * q) = 1 := by
    rw [pow_mul', h10pow]
    norm_num
  have hdvd : orderOf (10 : ZMod P) ∣ 2 * q := orderOf_dvd_of_pow_eq_one hpow1
  have hnq : ¬ orderOf (10 : ZMod P) ∣ q := by
    intro h
    have := orderOf_dvd_iff_pow_eq_one.mp h
    rw [h10pow] at this
    exact hneg this
  have hn2 : ¬ orderOf (10 : ZMod P) ∣ 2 := by
    intro h
    exact hsq10 (orderOf_dvd_iff_pow_eq_one.mp h)
  by_cases hqd : q ∣ orderOf (10 : ZMod P)
  · obtain ⟨e, he⟩ := hqd
    rw [he] at hdvd hnq ⊢
    have hdvd' : q * e ∣ q * 2 := by rwa [mul_comm 2 q] at hdvd
    have he2 : e ∣ 2 := (mul_dvd_mul_iff_left hq.ne_zero).mp hdvd'
    rcases (Nat.dvd_prime Nat.prime_two).mp he2 with h | h
    · subst h
      exact absurd (by simp) hnq
    · subst h
      omega
  · have hcop : Nat.Coprime (orderOf (10 : ZMod P)) q :=
      ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqd).symm
    exact absurd (hcop.dvd_of_dvd_mul_right hdvd) hn2

def polyQ : Polynomial ℤ := Polynomial.C 20 * Polynomial.X + Polynomial.C 3

def polyP : Polynomial ℤ := Polynomial.C 40 * Polynomial.X + Polynomial.C 7

theorem polyQ_ne_polyP : polyQ ≠ polyP := by
  intro h
  have := congrArg (Polynomial.eval 0) h
  norm_num [polyQ, polyP] at this

open Classical in
theorem main : Hypothesis → Result := by
  intro H
  unfold Hypothesis at H
  have hirr : ∀ f ∈ ({polyQ, polyP} : Finset (Polynomial ℤ)),
      Irreducible f ∧ 0 < f.leadingCoeff := by
    intro f hf
    rw [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl
    · exact lin_good 20 3 (by norm_num) ⟨-1, 7, by norm_num⟩
    · exact lin_good 40 7 (by norm_num) ⟨3, -17, by norm_num⟩
  have hfix : ∀ p : ℕ, p.Prime → ∃ n : ℤ,
      ¬ ((p : ℤ) ∣ (∏ f ∈ ({polyQ, polyP} : Finset (Polynomial ℤ)), f).eval n) := by
    intro p hp
    rw [Finset.prod_pair polyQ_ne_polyP]
    by_contra hcon
    push_neg at hcon
    have h0 : (p : ℤ) ∣ 21 := by
      have := hcon 0
      simpa [polyQ, polyP] using this
    have h1 : (p : ℤ) ∣ 1081 := by
      have := hcon 1
      simpa [polyQ, polyP] using this
    have h : (p : ℤ) ∣ 1 := by
      have e : (1 : ℤ) = 103 * 21 - 2 * 1081 := by norm_num
      rw [e]
      exact dvd_sub (dvd_mul_of_dvd_right h0 103) (dvd_mul_of_dvd_right h1 2)
    have h' : p ∣ 1 := by exact_mod_cast h
    exact hp.one_lt.ne' (Nat.dvd_one.mp h')
  have hS : Set.Infinite {n : ℕ | ∀ f ∈ ({polyQ, polyP} : Finset (Polynomial ℤ)),
      0 < f.eval (n : ℤ) ∧ Prime (f.eval (n : ℤ))} := H _ hirr hfix
  have hinj : Function.Injective (fun n : ℕ => 40 * n + 7) := by
    intro a b h
    have h' : 40 * a + 7 = 40 * b + 7 := h
    omega
  have himg : ((fun n : ℕ => 40 * n + 7) '' {n : ℕ | ∀ f ∈ ({polyQ, polyP} : Finset (Polynomial ℤ)),
      0 < f.eval (n : ℤ) ∧ Prime (f.eval (n : ℤ))}).Infinite :=
    (Set.infinite_image_iff hinj.injOn).mpr hS
  unfold Result
  refine Set.Infinite.mono ?_ himg
  rintro _ ⟨n, hn, rfl⟩
  have hn' : ∀ f ∈ ({polyQ, polyP} : Finset (Polynomial ℤ)),
      0 < f.eval (n : ℤ) ∧ Prime (f.eval (n : ℤ)) := hn
  have hq := (hn' polyQ (Finset.mem_insert_self _ _)).2
  have hp := (hn' polyP (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).2
  simp only [polyQ, polyP, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X] at hq hp
  have hq' : (20 * n + 3).Prime := Nat.prime_iff_prime_int.mpr (by exact_mod_cast hq)
  have hp' : (40 * n + 7).Prime := Nat.prime_iff_prime_int.mpr (by exact_mod_cast hp)
  show FullReptend (40 * n + 7)
  exact And.intro hp'
    (ten_primroot (40 * n + 7) (20 * n + 3) hp' hq' (by omega) (by omega) (by omega))
