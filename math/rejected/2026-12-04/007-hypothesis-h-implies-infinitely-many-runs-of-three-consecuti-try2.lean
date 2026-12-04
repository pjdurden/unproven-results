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
/-- `m` is a product of two distinct primes. -/
def IsSqfreeSemiprime (m : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ m = p * q

/-- There are infinitely many `n` such that each of `n`, `n + 1`, `n + 2` is a product of
two distinct primes. -/
def Result : Prop :=
  Set.Infinite
    {n : ℕ | IsSqfreeSemiprime n ∧ IsSqfreeSemiprime (n + 1) ∧ IsSqfreeSemiprime (n + 2)}

-- @@ Proof
open Polynomial

lemma lin_good (a b : ℤ) (ha : 0 < a) (hab : IsCoprime a b) :
    Irreducible (C a * X + C b) ∧ 0 < (C a * X + C b).leadingCoeff := by
  have ha0 : a ≠ 0 := ha.ne'
  refine ⟨?_, ?_⟩
  swap
  · rw [leadingCoeff_linear ha0]
    exact ha
  have hdeg : (C a * X + C b).degree = 1 := degree_linear ha0
  have h0 : (C a * X + C b).coeff 0 = b := by simp
  have h1 : (C a * X + C b).coeff 1 = a := by
    first
      | (rw [coeff_add, coeff_C_mul_X, coeff_C]; simp)
      | (simp only [coeff_add, coeff_C_mul, coeff_X_one, coeff_C]; simp)
      | (rw [coeff_add, coeff_C_mul, coeff_X_one, coeff_C]; simp)
      | (rw [coeff_add, coeff_C_mul, coeff_X_one, coeff_C_succ]; ring)
  obtain ⟨u, v, huv⟩ := hab
  have hrel : IsRelPrime b a := by
    intro d hdb hda
    apply isUnit_of_dvd_one
    rw [← huv]
    exact dvd_add (dvd_mul_of_dvd_right hda u) (dvd_mul_of_dvd_right hdb v)
  have hrel01 : IsRelPrime ((C a * X + C b).coeff 0) ((C a * X + C b).coeff 1) := by
    rw [h0, h1]
    exact hrel
  have hrel10 : IsRelPrime ((C a * X + C b).coeff 1) ((C a * X + C b).coeff 0) :=
    hrel01.symm
  first
    | (apply irreducible_of_degree_eq_one_of_isRelPrime_coeff <;> assumption)
    | (have hnat : (C a * X + C b).natDegree = 1 := natDegree_linear ha0; apply irreducible_of_degree_eq_one_of_isRelPrime_coeff <;> assumption)
    | (have hnat : (C a * X + C b).natDegree = 1 := natDegree_eq_of_degree_eq_some hdeg; apply irreducible_of_degree_eq_one_of_isRelPrime_coeff <;> assumption)
    | (have hprim : (C a * X + C b).IsPrimitive := by
          rw [isPrimitive_iff_isUnit_of_C_dvd]
          intro r hr
          rw [C_dvd_iff_dvd_coeff] at hr
          have hr0 := hr 0
          have hr1 := hr 1
          rw [h0] at hr0
          rw [h1] at hr1
          exact hrel hr0 hr1
       rw [hprim.irreducible_iff_irreducible_map_fraction_map (K := ℚ)]
       apply irreducible_of_degree_eq_one
       rw [degree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int]
       exact hdeg)

open Classical in
lemma eval_triple (n : ℤ) :
    (∏ f ∈ ({C 10 * X + C 11, C 15 * X + C 17, C 6 * X + C 7} : Finset (Polynomial ℤ)), f).eval n
      = (10 * n + 11) * ((15 * n + 17) * (6 * n + 7)) := by
  have h12 : (C 10 * X + C 11 : Polynomial ℤ) ≠ C 15 * X + C 17 := by
    intro h
    have := congrArg (eval (0 : ℤ)) h
    norm_num at this
  have h13 : (C 10 * X + C 11 : Polynomial ℤ) ≠ C 6 * X + C 7 := by
    intro h
    have := congrArg (eval (0 : ℤ)) h
    norm_num at this
  have h23 : (C 15 * X + C 17 : Polynomial ℤ) ≠ C 6 * X + C 7 := by
    intro h
    have := congrArg (eval (0 : ℤ)) h
    norm_num at this
  have h1nm : (C 10 * X + C 11 : Polynomial ℤ) ∉
      ({C 15 * X + C 17, C 6 * X + C 7} : Finset (Polynomial ℤ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨h12, h13⟩
  have h2nm : (C 15 * X + C 17 : Polynomial ℤ) ∉
      ({C 6 * X + C 7} : Finset (Polynomial ℤ)) := by
    simp only [Finset.mem_singleton]
    exact h23
  rw [Finset.prod_insert h1nm, Finset.prod_insert h2nm, Finset.prod_singleton]
  simp only [eval_mul, eval_add, eval_C, eval_X]
  try ring

open Classical in
theorem main : Hypothesis → Result := by
  intro H
  have hirr : ∀ f ∈ ({C 10 * X + C 11, C 15 * X + C 17, C 6 * X + C 7} : Finset (Polynomial ℤ)),
      Irreducible f ∧ 0 < f.leadingCoeff := by
    intro f hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl
    · exact lin_good 10 11 (by norm_num) ⟨-1, 1, by norm_num⟩
    · exact lin_good 15 17 (by norm_num) ⟨8, -7, by norm_num⟩
    · exact lin_good 6 7 (by norm_num) ⟨-1, 1, by norm_num⟩
  have hfix : ∀ p : ℕ, p.Prime → ∃ n : ℤ, ¬ ((p : ℤ) ∣
      (∏ f ∈ ({C 10 * X + C 11, C 15 * X + C 17, C 6 * X + C 7} : Finset (Polynomial ℤ)), f).eval n) := by
    intro p hp
    have hg : Nat.gcd 1309 27683 = 1 := by
      first
        | norm_num
        | rfl
        | decide
    by_cases h : p ∣ 1309
    · refine ⟨2, ?_⟩
      rw [eval_triple]
      intro h2
      have h3 : p ∣ 27683 := by
        have e : ((27683 : ℕ) : ℤ) = (10 * 2 + 11) * ((15 * 2 + 17) * (6 * 2 + 7)) := by
          norm_num
        have h4 : ((p : ℕ) : ℤ) ∣ ((27683 : ℕ) : ℤ) := by
          rw [e]
          exact h2
        exact_mod_cast h4
      have h5 := Nat.dvd_gcd h h3
      rw [hg] at h5
      have h6 := Nat.le_of_dvd one_pos h5
      have h7 := hp.two_le
      omega
    · refine ⟨0, ?_⟩
      rw [eval_triple]
      intro h2
      apply h
      have e : ((1309 : ℕ) : ℤ) = (10 * 0 + 11) * ((15 * 0 + 17) * (6 * 0 + 7)) := by
        norm_num
      have h4 : ((p : ℕ) : ℤ) ∣ ((1309 : ℕ) : ℤ) := by
        rw [e]
        exact h2
      exact_mod_cast h4
  have hinf := H _ hirr hfix
  unfold Result
  apply Set.infinite_of_not_bddAbove
  rintro ⟨M, hM⟩
  rw [mem_upperBounds] at hM
  refine hinf (Set.Finite.subset (Set.finite_Iic M) ?_)
  intro b hb
  rw [Set.mem_setOf_eq] at hb
  have hb1 := hb _ (Finset.mem_insert_self _ _)
  have hb2 := hb _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hb3 := hb _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_singleton_self _)))
  simp only [eval_add, eval_mul, eval_C, eval_X] at hb1 hb2 hb3
  have q1 : (10 * b + 11).Prime := by
    rw [Nat.prime_iff_prime_int]
    first
      | exact_mod_cast hb1.2
      | (push_cast; exact hb1.2)
  have q2 : (15 * b + 17).Prime := by
    rw [Nat.prime_iff_prime_int]
    first
      | exact_mod_cast hb2.2
      | (push_cast; exact hb2.2)
  have q3 : (6 * b + 7).Prime := by
    rw [Nat.prime_iff_prime_int]
    first
      | exact_mod_cast hb3.2
      | (push_cast; exact hb3.2)
  have hmem : (30 * b + 33) ∈ {n : ℕ | IsSqfreeSemiprime n ∧ IsSqfreeSemiprime (n + 1) ∧
      IsSqfreeSemiprime (n + 2)} := by
    show IsSqfreeSemiprime (30 * b + 33) ∧ IsSqfreeSemiprime (30 * b + 33 + 1) ∧
      IsSqfreeSemiprime (30 * b + 33 + 2)
    refine ⟨?_, ?_, ?_⟩
    · unfold IsSqfreeSemiprime
      exact ⟨3, 10 * b + 11, by norm_num, q1, by omega, by ring⟩
    · unfold IsSqfreeSemiprime
      exact ⟨2, 15 * b + 17, by norm_num, q2, by omega, by ring⟩
    · unfold IsSqfreeSemiprime
      exact ⟨5, 6 * b + 7, by norm_num, q3, by omega, by ring⟩
  have hle := hM _ hmem
  rw [Set.mem_Iic]
  omega
