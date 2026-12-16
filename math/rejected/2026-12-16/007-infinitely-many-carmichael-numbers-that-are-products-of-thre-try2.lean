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
/-- `n` is a Carmichael number: `n > 1`, `n` is not prime, and `n ∣ a ^ n - a` for every
integer `a`, i.e. `n` is a Fermat pseudoprime to every base. -/
def IsCarmichael (n : ℕ) : Prop :=
  1 < n ∧ ¬ n.Prime ∧ ∀ a : ℤ, (n : ℤ) ∣ a ^ n - a

/-- The number `(6k+1)(12k+1)(18k+1)`. -/
def chernick (k : ℕ) : ℕ := (6 * k + 1) * ((12 * k + 1) * (18 * k + 1))

/-- The linear polynomial `6X + 1`. -/
def Q1 : Polynomial ℤ := Polynomial.C 6 * Polynomial.X + Polynomial.C 1

/-- The linear polynomial `12X + 1`. -/
def Q2 : Polynomial ℤ := Polynomial.C 12 * Polynomial.X + Polynomial.C 1

/-- The linear polynomial `18X + 1`. -/
def Q3 : Polynomial ℤ := Polynomial.C 18 * Polynomial.X + Polynomial.C 1

/-- There are infinitely many Carmichael numbers that are a product of three distinct
primes forming an arithmetic progression. -/
def Result : Prop :=
  {n : ℕ | IsCarmichael n ∧ ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧
      p < q ∧ q < r ∧ q - p = r - q ∧ n = p * q * r}.Infinite

-- @@ Proof
open Polynomial

/-- The coefficient of `X` in a linear polynomial. -/
lemma coeff_one_linear (a b : ℤ) :
    (C a * X + C b : Polynomial ℤ).coeff 1 = a := by
  rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
    Polynomial.coeff_C_ne_zero one_ne_zero, mul_one, add_zero]

/-- A constant factor of a linear polynomial with coprime coefficients is a unit. -/
lemma isUnit_of_const_factor {a b : ℤ} (hab : IsCoprime a b)
    {x y : Polynomial ℤ} (hxy : C a * X + C b = x * y) (hx : x.natDegree = 0) :
    IsUnit x := by
  obtain ⟨c, rfl⟩ : ∃ c, x = C c := ⟨x.coeff 0, eq_C_of_natDegree_eq_zero hx⟩
  rw [Polynomial.isUnit_C]
  have h1 : a = c * y.coeff 1 := by
    have hr : (C c * y).coeff 1 = c * y.coeff 1 := by
      rw [Polynomial.coeff_C_mul]
    have hm : (C a * X + C b : Polynomial ℤ).coeff 1 = (C c * y).coeff 1 :=
      congrArg (fun q : Polynomial ℤ => q.coeff 1) hxy
    exact (coeff_one_linear a b).symm.trans (hm.trans hr)
  have h0 : b = c * y.coeff 0 := by
    have h := congrArg (fun q : Polynomial ℤ => q.coeff 0) hxy
    simpa using h
  exact hab.isUnit_of_dvd' ⟨_, h1⟩ ⟨_, h0⟩

/-- A linear integer polynomial with coprime coefficients is irreducible in `ℤ[X]`. -/
lemma irreducible_linear_int {a b : ℤ} (ha : a ≠ 0) (hab : IsCoprime a b) :
    Irreducible (C a * X + C b) := by
  have hd : (C a * X + C b).natDegree = 1 := natDegree_linear ha
  have hp0 : C a * X + C b ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hd
    exact zero_ne_one hd
  refine ⟨not_isUnit_of_natDegree_pos _ (by rw [hd]; norm_num), fun x y hxy => ?_⟩
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hp0 (by rw [hxy, zero_mul])
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact hp0 (by rw [hxy, mul_zero])
  have hsum : x.natDegree + y.natDegree = 1 := by
    rw [← Polynomial.natDegree_mul hx0 hy0, ← hxy]
    exact hd
  by_cases hx : x.natDegree = 0
  · exact Or.inl (isUnit_of_const_factor hab hxy hx)
  · have hy : y.natDegree = 0 := by omega
    exact Or.inr (isUnit_of_const_factor hab (hxy.trans (mul_comm x y)) hy)

/-- A natural number whose cast to `ℤ` is prime is prime. -/
lemma natPrime_of_intPrime {m : ℕ} (h : Prime ((m : ℕ) : ℤ)) : Nat.Prime m := by
  rw [Int.prime_iff_natAbs_prime] at h
  simpa using h

/-- Fermat's little theorem in Korselt form. -/
lemma dvd_pow_sub_self {p m : ℕ} (hp : p.Prime) (hm0 : m ≠ 0)
    (hm : (p - 1) ∣ (m - 1)) (a : ℤ) : (p : ℤ) ∣ a ^ m - a := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨t, ht⟩ := hm
  have hmt : m = (p - 1) * t + 1 := by
    have h1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    rw [← ht]
    omega
  have key : ∀ x : ZMod p, x ^ m = x := by
    intro x
    by_cases hx : x = 0
    · subst hx
      rw [zero_pow hm0]
    · rw [hmt, pow_succ, pow_mul, ZMod.pow_card_sub_one_eq_one hx, one_pow, one_mul]
  have hzero : ((a ^ m - a : ℤ) : ZMod p) = 0 := by
    push_cast
    rw [key]
    ring
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hzero

lemma mul3_lt {a b c d e f : ℕ} (h1 : a < d) (h2 : b ≤ e) (h3 : c ≤ f)
    (he : 0 < e) (hf : 0 < f) : a * (b * c) < d * (e * f) :=
  lt_of_le_of_lt (Nat.mul_le_mul (le_refl a) (Nat.mul_le_mul h2 h3))
    (mul_lt_mul_of_pos_right h1 (Nat.mul_pos he hf))

lemma chernick_strictMono : StrictMono chernick := by
  intro m n h
  simp only [chernick]
  exact mul3_lt (by omega) (by omega) (by omega) (by omega) (by omega)

lemma infinite_of_inj_subset {A T : Set ℕ} {g : ℕ → ℕ} (hg : Function.Injective g)
    (hA : A.Infinite) (h : ∀ n ∈ A, g n ∈ T) : T.Infinite := fun hfin =>
  hA (Set.Finite.subset (Set.Finite.preimage hg.injOn hfin) h)

theorem main : Hypothesis → Result := by
  intro H
  classical
  unfold Result
  have hirr : ∀ f ∈ ({Q1, Q2, Q3} : Finset (Polynomial ℤ)),
      Irreducible f ∧ 0 < f.leadingCoeff := by
    intro f hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl
    · simp only [Q1]
      refine ⟨irreducible_linear_int (by norm_num) isCoprime_one_right, ?_⟩
      rw [leadingCoeff_linear (show (6 : ℤ) ≠ 0 by norm_num)]
      norm_num
    · simp only [Q2]
      refine ⟨irreducible_linear_int (by norm_num) isCoprime_one_right, ?_⟩
      rw [leadingCoeff_linear (show (12 : ℤ) ≠ 0 by norm_num)]
      norm_num
    · simp only [Q3]
      refine ⟨irreducible_linear_int (by norm_num) isCoprime_one_right, ?_⟩
      rw [leadingCoeff_linear (show (18 : ℤ) ≠ 0 by norm_num)]
      norm_num
  have hfix : ∀ p : ℕ, p.Prime →
      ∃ n : ℤ, ¬ ((p : ℤ) ∣ (∏ f ∈ ({Q1, Q2, Q3} : Finset (Polynomial ℤ)), f).eval n) := by
    intro p hp
    refine ⟨0, ?_⟩
    have hval : (∏ f ∈ ({Q1, Q2, Q3} : Finset (Polynomial ℤ)), f).eval 0 = 1 := by
      rw [Polynomial.eval_prod]
      refine Finset.prod_eq_one ?_
      intro f hf
      simp only [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl | rfl <;> simp [Q1, Q2, Q3]
    rw [hval]
    intro hdvd
    have h1 : (p : ℤ) = 1 := Int.eq_one_of_dvd_one (by positivity) hdvd
    have h2 : p = 1 := by exact_mod_cast h1
    exact hp.one_lt.ne' h2
  have hA := H {Q1, Q2, Q3} hirr hfix
  refine infinite_of_inj_subset chernick_strictMono.injective hA ?_
  intro n hn
  simp only [Set.mem_ofPred_eq] at hn
  -- the three values are prime
  have e1 : Q1.eval (n : ℤ) = ((6 * n + 1 : ℕ) : ℤ) := by
    simp only [Q1, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    push_cast
    ring
  have e2 : Q2.eval (n : ℤ) = ((12 * n + 1 : ℕ) : ℤ) := by
    simp only [Q2, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    push_cast
    ring
  have e3 : Q3.eval (n : ℤ) = ((18 * n + 1 : ℕ) : ℤ) := by
    simp only [Q3, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    push_cast
    ring
  obtain ⟨-, hq1⟩ := hn Q1 (by simp)
  obtain ⟨-, hq2⟩ := hn Q2 (by simp)
  obtain ⟨-, hq3⟩ := hn Q3 (by simp)
  rw [e1] at hq1
  rw [e2] at hq2
  rw [e3] at hq3
  have hp1 : Nat.Prime (6 * n + 1) := natPrime_of_intPrime hq1
  have hp2 : Nat.Prime (12 * n + 1) := natPrime_of_intPrime hq2
  have hp3 : Nat.Prime (18 * n + 1) := natPrime_of_intPrime hq3
  have hk : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact absurd hp1 (by norm_num)
    · exact hpos
  -- size and Korselt data
  have hNeq : chernick n = 1296 * n ^ 3 + 396 * n ^ 2 + 36 * n + 1 := by
    simp only [chernick]; ring
  have hNsub : chernick n - 1 = 1296 * n ^ 3 + 396 * n ^ 2 + 36 * n := by
    rw [hNeq, Nat.add_sub_cancel]
  have hNpos : 1 < chernick n := by
    have hprod : 0 < (12 * n + 1) * (18 * n + 1) := Nat.mul_pos (by omega) (by omega)
    calc (1 : ℕ) < 6 * n + 1 := by omega
      _ ≤ (6 * n + 1) * ((12 * n + 1) * (18 * n + 1)) :=
          le_mul_of_one_le_right (Nat.zero_le _) hprod
      _ = chernick n := rfl
  have hne : chernick n ≠ 0 := by omega
  have d1 : (6 * n + 1 - 1) ∣ (chernick n - 1) := by
    rw [hNsub, Nat.add_sub_cancel]
    exact ⟨216 * n ^ 2 + 66 * n + 6, by ring⟩
  have d2 : (12 * n + 1 - 1) ∣ (chernick n - 1) := by
    rw [hNsub, Nat.add_sub_cancel]
    exact ⟨108 * n ^ 2 + 33 * n + 3, by ring⟩
  have d3 : (18 * n + 1 - 1) ∣ (chernick n - 1) := by
    rw [hNsub, Nat.add_sub_cancel]
    exact ⟨72 * n ^ 2 + 22 * n + 2, by ring⟩
  -- the Carmichael congruence
  have hcar : ∀ a : ℤ, ((chernick n : ℕ) : ℤ) ∣ a ^ (chernick n) - a := by
    intro a
    have k1 := dvd_pow_sub_self hp1 hne d1 a
    have k2 := dvd_pow_sub_self hp2 hne d2 a
    have k3 := dvd_pow_sub_self hp3 hne d3 a
    have c12 : IsCoprime ((6 * n + 1 : ℕ) : ℤ) ((12 * n + 1 : ℕ) : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hp1 hp2).mpr (by omega))
    have c13 : IsCoprime ((6 * n + 1 : ℕ) : ℤ) ((18 * n + 1 : ℕ) : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hp1 hp3).mpr (by omega))
    have c23 : IsCoprime ((12 * n + 1 : ℕ) : ℤ) ((18 * n + 1 : ℕ) : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hp2 hp3).mpr (by omega))
    have hmain : ((6 * n + 1 : ℕ) : ℤ) * (((12 * n + 1 : ℕ) : ℤ) * ((18 * n + 1 : ℕ) : ℤ)) ∣
        a ^ (chernick n) - a :=
      (c12.mul_right c13).mul_dvd k1 (c23.mul_dvd k2 k3)
    have hcast : ((chernick n : ℕ) : ℤ) =
        ((6 * n + 1 : ℕ) : ℤ) * (((12 * n + 1 : ℕ) : ℤ) * ((18 * n + 1 : ℕ) : ℤ)) := by
      simp only [chernick]
      push_cast
      ring
    rw [hcast]
    exact hmain
  -- compositeness
  have hNcomp : ¬ (chernick n).Prime := by
    intro hpr
    have hdvd : (6 * n + 1) ∣ chernick n := ⟨(12 * n + 1) * (18 * n + 1), rfl⟩
    rcases hpr.eq_one_or_self_of_dvd _ hdvd with h | h
    · exact absurd (h ▸ hp1) Nat.not_prime_one
    · have h0 : 0 < 6 * n + 1 := by omega
      have hb : (12 * n + 1) * (18 * n + 1) = 1 := by
        refine Nat.eq_of_mul_eq_mul_left h0 ?_
        rw [mul_one]
        exact h.symm
      have ha : 13 ≤ 12 * n + 1 := by omega
      have hc : 19 ≤ 18 * n + 1 := by omega
      nlinarith [hb, ha, hc]
  exact ⟨⟨hNpos, hNcomp, hcar⟩, 6 * n + 1, 12 * n + 1, 18 * n + 1, hp1, hp2, hp3,
    by omega, by omega, by omega, by simp only [chernick, mul_assoc]⟩
