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
/-- There are infinitely many primes `p` for which the Mersenne number `2 ^ p - 1` is composite
(not prime). -/
def Result : Prop :=
  Set.Infinite {p : ℕ | p.Prime ∧ ¬ (2 ^ p - 1).Prime}

-- @@ Proof
open Polynomial

lemma irr_lin (a b : ℤ) (ha : a ≠ 0) (hab : IsCoprime a b) :
    Irreducible (C a * X + C b : Polynomial ℤ) := by
  have c1 : (C a * X + C b : Polynomial ℤ).coeff 1 = a := by
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
      Polynomial.coeff_C]
    simp
  have c0 : (C a * X + C b : Polynomial ℤ).coeff 0 = b := by
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_zero,
      Polynomial.coeff_C]
    simp
  have hprim : (C a * X + C b : Polynomial ℤ).IsPrimitive := by
    intro r hr
    rw [Polynomial.C_dvd_iff_dvd_coeff] at hr
    have h1 := hr 1
    have h0 := hr 0
    rw [c1] at h1
    rw [c0] at h0
    obtain ⟨u, v, huv⟩ := hab
    have h : r ∣ u * a + v * b :=
      dvd_add (dvd_mul_of_dvd_right h1 u) (dvd_mul_of_dvd_right h0 v)
    rw [huv] at h
    exact isUnit_of_dvd_one h
  rw [Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim]
  apply Polynomial.irreducible_of_degree_eq_one
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C,
    Polynomial.map_X]
  apply Polynomial.degree_linear
  simpa using ha

lemma two_pow_big : ∀ m : ℕ, 2 * (m + 7) + 3 < 2 ^ (m + 7) := by
  intro m
  induction m with
  | zero => norm_num
  | succ k ih =>
    rw [show k + 1 + 7 = (k + 7) + 1 by ring, pow_succ]
    omega

lemma mersenne_comp (q : ℕ) (hr : (2 * q + 1).Prime) (hq4 : q % 4 = 3)
    (hq7 : 7 ≤ q) : ¬ (2 ^ q - 1).Prime := by
  have : Fact (2 * q + 1).Prime := ⟨hr⟩
  have hr2 : 2 * q + 1 ≠ 2 := by omega
  have hmod : (2 * q + 1) % 8 = 7 := by omega
  have hsq : IsSquare (2 : ZMod (2 * q + 1)) :=
    (ZMod.exists_sq_eq_two_iff (p := 2 * q + 1) hr2).mpr (Or.inr hmod)
  have h20 : (2 : ZMod (2 * q + 1)) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod (2 * q + 1)) = 0 := by exact_mod_cast h
    rw [CharP.cast_eq_zero_iff (ZMod (2 * q + 1)) (2 * q + 1)] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  have hpow : (2 : ZMod (2 * q + 1)) ^ ((2 * q + 1) / 2) = 1 :=
    (ZMod.euler_criterion (p := 2 * q + 1) h20).mp hsq
  have hdiv : (2 * q + 1) / 2 = q := by omega
  rw [hdiv] at hpow
  have h1 : 1 ≤ 2 ^ q := Nat.one_le_pow _ _ (by norm_num)
  have hcast : ((2 ^ q - 1 : ℕ) : ZMod (2 * q + 1)) = 0 := by
    rw [Nat.cast_sub h1]
    simp [hpow]
  have hdvd : 2 * q + 1 ∣ 2 ^ q - 1 :=
    (CharP.cast_eq_zero_iff (ZMod (2 * q + 1)) (2 * q + 1) (2 ^ q - 1)).mp hcast
  have hb : 2 * q + 3 < 2 ^ q := by
    have := two_pow_big (q - 7)
    rwa [show q - 7 + 7 = q by omega] at this
  intro hP
  rcases hP.eq_one_or_self_of_dvd (2 * q + 1) hdvd with h | h
  · omega
  · omega

theorem main : Hypothesis → Result := by
  intro hH
  classical
  unfold Result
  have ef : ∀ m : ℤ, (C 4 * X + C 3 : Polynomial ℤ).eval m = 4 * m + 3 := by
    intro m; simp
  have eg : ∀ m : ℤ, (C 8 * X + C 7 : Polynomial ℤ).eval m = 8 * m + 7 := by
    intro m; simp
  have hne : (C 4 * X + C 3 : Polynomial ℤ) ≠ C 8 * X + C 7 := by
    intro h
    have := congrArg (Polynomial.eval 0) h
    rw [ef, eg] at this
    norm_num at this
  have h1 : ∀ f ∈ ({C 4 * X + C 3, C 8 * X + C 7} : Finset (Polynomial ℤ)),
      Irreducible f ∧ 0 < f.leadingCoeff := by
    intro f hf
    rw [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl
    · refine ⟨irr_lin 4 3 (by norm_num) ⟨1, -1, by norm_num⟩, ?_⟩
      rw [Polynomial.leadingCoeff_linear (by norm_num)]
      norm_num
    · refine ⟨irr_lin 8 7 (by norm_num) ⟨1, -1, by norm_num⟩, ?_⟩
      rw [Polynomial.leadingCoeff_linear (by norm_num)]
      norm_num
  have h2 : ∀ p : ℕ, p.Prime → ∃ n : ℤ, ¬ ((p : ℤ) ∣
      (∏ f ∈ ({C 4 * X + C 3, C 8 * X + C 7} : Finset (Polynomial ℤ)), f).eval n) := by
    intro p hp
    rw [Finset.prod_pair hne]
    by_contra hcon
    push_neg at hcon
    have a : (p : ℤ) ∣ 21 := by
      have := hcon 0
      rw [Polynomial.eval_mul, ef, eg] at this
      norm_num at this ⊢
      exact this
    have b : (p : ℤ) ∣ 253 := by
      have := hcon 2
      rw [Polynomial.eval_mul, ef, eg] at this
      norm_num at this ⊢
      exact this
    have h1' : (p : ℤ) ∣ 1 := by
      convert dvd_sub b (dvd_mul_of_dvd_right a 12) using 1
      norm_num
    exact hp.not_dvd_one (by exact_mod_cast h1')
  have hT := hH _ h1 h2
  apply Set.infinite_of_not_bddAbove
  rintro ⟨M, hM⟩
  obtain ⟨n, hn, hMn⟩ := hT.exists_gt M
  simp only [Set.mem_setOf_eq] at hn
  have hA := (hn _ (Finset.mem_insert_self _ _)).2
  have hB := (hn _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).2
  rw [ef] at hA
  rw [eg] at hB
  have hq : (4 * n + 3).Prime := Nat.prime_iff_prime_int.mpr (by
    have e : ((4 * n + 3 : ℕ) : ℤ) = 4 * (n : ℤ) + 3 := by push_cast; ring
    rw [e]; exact hA)
  have hr : (2 * (4 * n + 3) + 1).Prime := Nat.prime_iff_prime_int.mpr (by
    have e : ((2 * (4 * n + 3) + 1 : ℕ) : ℤ) = 8 * (n : ℤ) + 7 := by push_cast; ring
    rw [e]; exact hB)
  have hmem : 4 * n + 3 ∈ {p : ℕ | p.Prime ∧ ¬ (2 ^ p - 1).Prime} :=
    ⟨hq, mersenne_comp (4 * n + 3) hr (by omega) (by omega)⟩
  have := hM hmem
  omega
