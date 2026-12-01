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
def IsDistinctSemiprime (m : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ m = p * q

/-- Infinitely many runs of three consecutive integers, each a product of two distinct primes. -/
def Result : Prop :=
  Set.Infinite {n : ℕ | IsDistinctSemiprime n ∧ IsDistinctSemiprime (n + 1) ∧
    IsDistinctSemiprime (n + 2)}

-- @@ Proof
open Polynomial

lemma lin_good (a b : ℤ) (ha : 0 < a) (hab : IsCoprime a b) :
    Irreducible (C a * X + C b) ∧ 0 < (C a * X + C b).leadingCoeff := by
  have ha0 : a ≠ 0 := ne_of_gt ha
  refine ⟨?_, by rw [leadingCoeff_linear ha0]; exact ha⟩
  have e1 : (C a * X + C b).coeff 1 = a := by
    rw [coeff_add, coeff_C_mul, coeff_X_one, coeff_C]; simp
  have e0 : (C a * X + C b).coeff 0 = b := by
    rw [coeff_add, coeff_C_mul, coeff_X_zero, coeff_C_zero]; simp
  have hprim : (C a * X + C b).IsPrimitive := by
    intro r hr
    rw [C_dvd_iff_dvd_coeff] at hr
    have h1 := hr 1
    have h0 := hr 0
    rw [e1] at h1
    rw [e0] at h0
    exact hab.isUnit_of_dvd' h1 h0
  rw [Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim]
  apply irreducible_of_degree_eq_one
  rw [degree_map_eq_of_injective (RingHom.injective_int _), degree_linear ha0]

open Classical in
def wS : Finset ℤ[X] := {C 10 * X + C 1, C 15 * X + C 2, C 6 * X + C 1}

lemma wS_mem (f : ℤ[X]) (hf : f ∈ wS) :
    f = C 10 * X + C 1 ∨ f = C 15 * X + C 2 ∨ f = C 6 * X + C 1 := by
  simpa [wS] using hf

lemma wS_irr : ∀ f ∈ wS, Irreducible f ∧ 0 < f.leadingCoeff := by
  intro f hf
  rcases wS_mem f hf with rfl | rfl | rfl
  · exact lin_good 10 1 (by norm_num) isCoprime_one_right
  · exact lin_good 15 2 (by norm_num) ⟨1, -7, by norm_num⟩
  · exact lin_good 6 1 (by norm_num) isCoprime_one_right

lemma wS_fix : ∀ p : ℕ, p.Prime → ∃ n : ℤ, ¬ ((p : ℤ) ∣ (∏ f ∈ wS, f).eval n) := by
  intro p hp
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have h2le := hp.two_le
  by_cases h2 : p = 2
  · refine ⟨1, ?_⟩
    intro hd
    rw [eval_prod] at hd
    obtain ⟨f, hf, hdvd⟩ := hpZ.exists_mem_finset_dvd hd
    have hp2 : (p : ℤ) = 2 := by rw [h2]; norm_num
    rw [hp2] at hdvd
    rcases wS_mem f hf with rfl | rfl | rfl <;>
      simp only [eval_add, eval_mul, eval_C, eval_X] at hdvd <;> omega
  · refine ⟨0, ?_⟩
    intro hd
    rw [eval_prod] at hd
    obtain ⟨f, hf, hdvd⟩ := hpZ.exists_mem_finset_dvd hd
    rcases wS_mem f hf with rfl | rfl | rfl <;>
      simp only [eval_add, eval_mul, eval_C, eval_X] at hdvd <;>
      · have := Int.le_of_dvd (by norm_num) hdvd
        omega

theorem main : Hypothesis → Result := by
  intro H
  have hS := H wS wS_irr wS_fix
  have hinj : Function.Injective (fun t : ℕ => 30 * t + 3) := by
    intro a b h
    have h' : 30 * a + 3 = 30 * b + 3 := h
    omega
  refine (Set.Infinite.image (fun _ _ _ _ h => hinj h) hS).mono ?_
  rintro _ ⟨t, ht, rfl⟩
  have ht' : ∀ f ∈ wS, 0 < f.eval (t : ℤ) ∧ Prime (f.eval (t : ℤ)) := ht
  have m1 : C 10 * X + C 1 ∈ wS := by simp [wS]
  have m2 : C 15 * X + C 2 ∈ wS := by simp [wS]
  have m3 : C 6 * X + C 1 ∈ wS := by simp [wS]
  have p1 : Nat.Prime (10 * t + 1) := by
    have h := (ht' _ m1).2
    simp only [eval_add, eval_mul, eval_C, eval_X] at h
    rw [Nat.prime_iff_prime_int]; push_cast; exact h
  have p2 : Nat.Prime (15 * t + 2) := by
    have h := (ht' _ m2).2
    simp only [eval_add, eval_mul, eval_C, eval_X] at h
    rw [Nat.prime_iff_prime_int]; push_cast; exact h
  have p3 : Nat.Prime (6 * t + 1) := by
    have h := (ht' _ m3).2
    simp only [eval_add, eval_mul, eval_C, eval_X] at h
    rw [Nat.prime_iff_prime_int]; push_cast; exact h
  have ht0 : t ≠ 0 := by
    rintro rfl
    norm_num at p1
  show IsDistinctSemiprime (30 * t + 3) ∧ IsDistinctSemiprime (30 * t + 3 + 1) ∧
    IsDistinctSemiprime (30 * t + 3 + 2)
  refine ⟨⟨3, 10 * t + 1, by norm_num, p1, by omega, by ring⟩,
    ⟨2, 15 * t + 2, by norm_num, p2, by omega, by ring⟩,
    ⟨5, 6 * t + 1, by norm_num, p3, by omega, by ring⟩⟩
