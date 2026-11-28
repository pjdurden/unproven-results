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
/-- `n` is the product of two distinct primes. -/
def TwoPrimeProduct (n : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p * q

/-- Infinitely many `n` have `n`, `n+1`, `n+2` all products of two distinct primes. -/
def Result : Prop :=
  Set.Infinite {n : ℕ | TwoPrimeProduct n ∧ TwoPrimeProduct (n + 1) ∧ TwoPrimeProduct (n + 2)}

-- @@ Proof
open Polynomial

lemma irr_lin (a b : ℤ) (ha : 0 < a) (hab : IsCoprime a b) :
    Irreducible (C a * X + C b) := by
  have hdeg : (C a * X + C b).natDegree = 1 := natDegree_linear ha.ne'
  have hc1 : (C a * X + C b).coeff 1 = a := by
    first
      | (rw [coeff_add, coeff_C_mul, coeff_X_one, coeff_C]; simp)
      | simp [coeff_C]
  have hc0 : (C a * X + C b).coeff 0 = b := by simp
  refine irreducible_iff.mpr ⟨fun hu => ?_, fun g h hgh => ?_⟩
  · have := natDegree_eq_zero_of_isUnit hu
    omega
  · have hg0 : g ≠ 0 := by
      rintro rfl
      rw [zero_mul] at hgh
      rw [hgh] at hdeg
      simp at hdeg
    have hh0 : h ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hgh
      rw [hgh] at hdeg
      simp at hdeg
    have hsum : g.natDegree + h.natDegree = 1 := by
      rw [← natDegree_mul hg0 hh0, ← hgh, hdeg]
    rw [hgh] at hc1 hc0
    rcases Nat.eq_zero_or_pos g.natDegree with hg | hg
    · obtain ⟨c, rfl⟩ : ∃ c, g = C c := ⟨_, eq_C_of_natDegree_eq_zero hg⟩
      rw [coeff_C_mul] at hc1 hc0
      left
      exact isUnit_C.mpr (hab.isUnit_of_dvd' (Dvd.intro _ hc1) (Dvd.intro _ hc0))
    · have hh : h.natDegree = 0 := by omega
      obtain ⟨c, rfl⟩ : ∃ c, h = C c := ⟨_, eq_C_of_natDegree_eq_zero hh⟩
      rw [coeff_mul_C] at hc1 hc0
      right
      exact isUnit_C.mpr (hab.isUnit_of_dvd' (Dvd.intro_left _ hc1) (Dvd.intro_left _ hc0))

lemma lin_ok (a b : ℤ) (ha : 0 < a) (hab : IsCoprime a b) :
    Irreducible (C a * X + C b) ∧ 0 < (C a * X + C b).leadingCoeff := by
  refine ⟨irr_lin a b ha hab, ?_⟩
  rw [leadingCoeff_linear ha.ne']
  exact ha

def polyA : Polynomial ℤ := C 10 * X + C 11
def polyB : Polynomial ℤ := C 15 * X + C 17
def polyC : Polynomial ℤ := C 6 * X + C 7

lemma polyAB : polyA ≠ polyB := by
  intro h
  have := congrArg (eval (0:ℤ)) h
  norm_num [polyA, polyB] at this

lemma polyAC : polyA ≠ polyC := by
  intro h
  have := congrArg (eval (0:ℤ)) h
  norm_num [polyA, polyC] at this

lemma polyBC : polyB ≠ polyC := by
  intro h
  have := congrArg (eval (0:ℤ)) h
  norm_num [polyB, polyC] at this

def S3 : Finset (Polynomial ℤ) :=
  Finset.cons polyA (Finset.cons polyB {polyC} (by rw [Finset.mem_singleton]; exact polyBC))
    (by
      rw [Finset.mem_cons, Finset.mem_singleton]
      rintro (h | h)
      exacts [polyAB h, polyAC h])

theorem main : Hypothesis → Result := by
  intro H
  unfold Hypothesis at H
  unfold Result
  have hirr : ∀ f ∈ S3, Irreducible f ∧ 0 < f.leadingCoeff := by
    intro f hf
    simp only [S3, Finset.mem_cons, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl
    · exact lin_ok 10 11 (by norm_num) ⟨-1, 1, by norm_num⟩
    · exact lin_ok 15 17 (by norm_num) ⟨8, -7, by norm_num⟩
    · exact lin_ok 6 7 (by norm_num) ⟨-1, 1, by norm_num⟩
  have hfix : ∀ p : ℕ, p.Prime → ∃ n : ℤ, ¬ ((p : ℤ) ∣ (∏ f ∈ S3, f).eval n) := by
    intro p hp
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    have hprod : (∏ f ∈ S3, f) = polyA * (polyB * polyC) := by
      simp only [S3, Finset.prod_cons, Finset.prod_singleton]
    have d0 := hcon 0
    have d2 := hcon 2
    rw [hprod] at d0 d2
    have v0 : eval (0:ℤ) (polyA * (polyB * polyC)) = 1309 := by
      norm_num [polyA, polyB, polyC]
    have v2 : eval (2:ℤ) (polyA * (polyB * polyC)) = 27683 := by
      norm_num [polyA, polyB, polyC]
    rw [v0] at d0
    rw [v2] at d2
    have e0 : p ∣ 1309 := by exact_mod_cast d0
    have e2 : p ∣ 27683 := by exact_mod_cast d2
    have hg := Nat.dvd_gcd e0 e2
    have hgcd : Nat.gcd 1309 27683 = 1 := by norm_num
    rw [hgcd] at hg
    exact hp.ne_one (Nat.dvd_one.mp hg)
  have key := H S3 hirr hfix
  apply Set.infinite_of_not_bddAbove
  rintro ⟨N, hN⟩
  apply key
  apply (Set.finite_Iic N).subset
  intro m hm
  simp only [Set.mem_setOf_eq] at hm
  have q1 : (10 * m + 11).Prime := by
    rw [Nat.prime_iff_prime_int]
    have := (hm polyA (by simp [S3])).2
    simpa [polyA] using this
  have q2 : (15 * m + 17).Prime := by
    rw [Nat.prime_iff_prime_int]
    have := (hm polyB (by simp [S3])).2
    simpa [polyB] using this
  have q3 : (6 * m + 7).Prime := by
    rw [Nat.prime_iff_prime_int]
    have := (hm polyC (by simp [S3])).2
    simpa [polyC] using this
  have hmem : 30 * m + 33 ∈
      {n : ℕ | TwoPrimeProduct n ∧ TwoPrimeProduct (n + 1) ∧ TwoPrimeProduct (n + 2)} := by
    simp only [Set.mem_setOf_eq, TwoPrimeProduct]
    refine ⟨⟨3, 10 * m + 11, Nat.prime_three, q1, by omega, by ring⟩,
      ⟨2, 15 * m + 17, Nat.prime_two, q2, by omega, by ring⟩,
      ⟨5, 6 * m + 7, by norm_num, q3, by omega, by ring⟩⟩
  have hle : 30 * m + 33 ≤ N := hN hmem
  rw [Set.mem_Iic]
  omega
