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
/-- There are infinitely many primes `p` whose Mersenne number `2 ^ p - 1` is not prime. -/
def Result : Prop :=
  Set.Infinite {p : ℕ | p.Prime ∧ ¬ (2 ^ p - 1).Prime}

-- @@ Proof
open Polynomial

lemma lin_deg (a b : ℤ) (ha : a ≠ 0) : (C a * X + C b : ℤ[X]).natDegree = 1 := by
  first
  | exact natDegree_linear ha
  | compute_degree!

lemma lin_lc (a b : ℤ) (ha : a ≠ 0) : (C a * X + C b : ℤ[X]).leadingCoeff = a := by
  first
  | exact leadingCoeff_linear ha
  | (rw [Polynomial.leadingCoeff, lin_deg a b ha]; simp [coeff_C])

lemma lin_irr (a b : ℤ) (ha : a ≠ 0) (hab : a - b = 1) :
    Irreducible (C a * X + C b : ℤ[X]) := by
  have hdeg := lin_deg a b ha
  have hne : (C a * X + C b : ℤ[X]) ≠ 0 := by
    intro h
    rw [h] at hdeg
    simp at hdeg
  have c1 : (C a * X + C b : ℤ[X]).coeff 1 = a := by
    first
    | (rw [coeff_add, coeff_C_mul, coeff_X_one, coeff_C]; simp)
    | (simp only [coeff_add, coeff_C_mul, coeff_X_one, coeff_C]; simp)
    | simp [coeff_C, coeff_X]
  have c0 : (C a * X + C b : ℤ[X]).coeff 0 = b := by
    first
    | (rw [coeff_add, coeff_C_mul, coeff_X_zero, coeff_C]; simp)
    | simp [coeff_C]
  have key : ∀ g h : ℤ[X], C a * X + C b = g * h → g.natDegree = 0 → IsUnit g := by
    intro g h hgh hg0
    obtain ⟨c, rfl⟩ : ∃ c, g = C c := ⟨_, eq_C_of_natDegree_eq_zero hg0⟩
    have e1 : (C a * X + C b : ℤ[X]).coeff 1 = (C c * h).coeff 1 := by rw [hgh]
    have e0 : (C a * X + C b : ℤ[X]).coeff 0 = (C c * h).coeff 0 := by rw [hgh]
    rw [coeff_C_mul] at e1 e0
    refine isUnit_C.mpr (isUnit_of_dvd_one ⟨h.coeff 1 - h.coeff 0, ?_⟩)
    linear_combination e1 - c1 - e0 + c0 - hab
  refine irreducible_iff.mpr ⟨?_, ?_⟩
  · intro hu
    have h0 := natDegree_eq_zero_of_isUnit hu
    rw [hdeg] at h0
    omega
  · intro g h hgh
    have hg0 : g ≠ 0 := by
      rintro rfl
      apply hne
      rw [hgh, zero_mul]
    have hh0 : h ≠ 0 := by
      rintro rfl
      apply hne
      rw [hgh, mul_zero]
    have hsum : g.natDegree + h.natDegree = 1 := by
      rw [← natDegree_mul hg0 hh0, ← hgh, hdeg]
    rcases Nat.eq_zero_or_pos g.natDegree with h0 | h0
    · left
      exact key g h hgh h0
    · right
      have h1 : h.natDegree = 0 := by omega
      exact key h g (by rw [hgh, mul_comm]) h1

lemma two_pow_gt' (k : ℕ) : 2 * (k + 4) + 2 < 2 ^ (k + 4) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [show k + 1 + 4 = (k + 4) + 1 by ring, pow_succ]
    omega

lemma two_pow_gt (p : ℕ) (hp : 4 ≤ p) : 2 * p + 2 < 2 ^ p := by
  have h := two_pow_gt' (p - 4)
  rwa [show p - 4 + 4 = p by omega] at h

lemma sg_dvd (p : ℕ) (hq : (2 * p + 1).Prime) (h8 : (2 * p + 1) % 8 = 7) :
    (2 * p + 1) ∣ 2 ^ p - 1 := by
  set q := 2 * p + 1 with hqdef
  haveI := Fact.mk hq
  have hq2 : q ≠ 2 := by omega
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
    rw [CharP.cast_eq_zero_iff (ZMod q) q] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  have hsq : IsSquare (2 : ZMod q) := by
    first
    | exact (ZMod.exists_sq_eq_two_iff hq2).mpr (Or.inr h8)
    | exact (ZMod.exists_sq_eq_two_iff (p := q) hq2).mpr (Or.inr h8)
  have hpow : (2 : ZMod q) ^ (q / 2) = 1 := by
    first
    | exact (ZMod.euler_criterion q h2ne).mp hsq
    | exact (ZMod.euler_criterion h2ne).mp hsq
  have hq2' : q / 2 = p := by omega
  rw [hq2'] at hpow
  have h1 : 1 ≤ 2 ^ p := Nat.one_le_two_pow
  rw [← CharP.cast_eq_zero_iff (ZMod q) q]
  first
  | (rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, hpow, Nat.cast_one, sub_self])
  | simp [Nat.cast_sub h1, hpow]

lemma inf_of_map (A R : Set ℕ) (hA : A.Infinite) (hmap : ∀ n ∈ A, 4 * n + 3 ∈ R) :
    R.Infinite := by
  have hinjOn : Set.InjOn (fun n : ℕ => 4 * n + 3) A := by
    intro a _ b _ h
    have h' : 4 * a + 3 = 4 * b + 3 := h
    omega
  have himg : ((fun n : ℕ => 4 * n + 3) '' A).Infinite := by
    first
    | exact hA.image hinjOn
    | exact Set.Infinite.image hinjOn hA
    | exact (Set.infinite_image_iff hinjOn).mpr hA
  apply himg.mono
  rintro _ ⟨n, hn, rfl⟩
  exact hmap n hn

open Classical in
theorem main : Hypothesis → Result := by
  intro H
  have hne : (C 4 * X + C 3 : ℤ[X]) ≠ C 8 * X + C 7 := by
    intro h
    have h0 := congrArg (fun p : ℤ[X] => p.coeff 0) h
    simp [coeff_C] at h0
  have hc1 : ∀ f ∈ ({C 4 * X + C 3, C 8 * X + C 7} : Finset ℤ[X]),
      Irreducible f ∧ 0 < f.leadingCoeff := by
    intro f hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl
    · exact ⟨lin_irr 4 3 (by norm_num) (by norm_num),
        by rw [lin_lc 4 3 (by norm_num)]; norm_num⟩
    · exact ⟨lin_irr 8 7 (by norm_num) (by norm_num),
        by rw [lin_lc 8 7 (by norm_num)]; norm_num⟩
  have hc2 : ∀ p : ℕ, p.Prime → ∃ n : ℤ,
      ¬ ((p : ℤ) ∣ (∏ f ∈ ({C 4 * X + C 3, C 8 * X + C 7} : Finset ℤ[X]), f).eval n) := by
    intro p hp
    refine ⟨-1, ?_⟩
    intro hd
    have hv : (∏ f ∈ ({C 4 * X + C 3, C 8 * X + C 7} : Finset ℤ[X]), f).eval (-1) = 1 := by
      rw [Finset.prod_pair hne]
      simp <;> norm_num
    rw [hv] at hd
    have h1 : p ∣ 1 := by exact_mod_cast hd
    have h2 := Nat.le_of_dvd one_pos h1
    have h3 := hp.two_le
    omega
  have hS := H _ hc1 hc2
  have hA := hS.diff (Set.finite_singleton 0)
  unfold Result
  refine inf_of_map _ _ hA ?_
  intro n hn
  obtain ⟨hnS, hn0⟩ := hn
  have hn1 : 1 ≤ n := by
    have : n ≠ 0 := fun h => hn0 (by simp [h])
    omega
  simp only [Set.mem_setOf_eq] at hnS
  have h1 := hnS (C 4 * X + C 3) (by simp)
  have h2 := hnS (C 8 * X + C 7) (by simp)
  have e1 : (C 4 * X + C 3 : ℤ[X]).eval (n : ℤ) = ((4 * n + 3 : ℕ) : ℤ) := by
    simp <;> ring
  have e2 : (C 8 * X + C 7 : ℤ[X]).eval (n : ℤ) = ((2 * (4 * n + 3) + 1 : ℕ) : ℤ) := by
    simp <;> ring
  have hp : (4 * n + 3).Prime := by
    have h := h1.2
    rw [e1] at h
    exact Nat.prime_iff_prime_int.mpr h
  have hq : (2 * (4 * n + 3) + 1).Prime := by
    have h := h2.2
    rw [e2] at h
    exact Nat.prime_iff_prime_int.mpr h
  simp only [Set.mem_setOf_eq]
  refine ⟨hp, ?_⟩
  intro hM
  have hdvd := sg_dvd (4 * n + 3) hq (by omega)
  have hbig := two_pow_gt (4 * n + 3) (by omega)
  rcases hM.eq_one_or_self_of_dvd _ hdvd with h | h <;> omega
