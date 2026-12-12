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
/-- `m` is a product of two (not necessarily distinct) primes. -/
def IsSemiprime (m : ℕ) : Prop := ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p * q

/-- There are infinitely many `m` with `m`, `m+1`, `m+2` all products of two primes. -/
def Result : Prop :=
  Set.Infinite {m : ℕ | IsSemiprime m ∧ IsSemiprime (m + 1) ∧ IsSemiprime (m + 2)}

-- @@ Proof
open Polynomial

lemma lin_irred (a b u v : ℤ) (ha : a ≠ 0) (h : a * u + b * v = 1) :
    Irreducible (C a * X + C b : Polynomial ℤ) := by
  have hprim : (C a * X + C b : Polynomial ℤ).IsPrimitive := by
    intro r hr
    rw [Polynomial.C_dvd_iff_dvd_coeff] at hr
    have h1 := hr 1
    have h0 := hr 0
    rw [coeff_add, coeff_C_mul, coeff_X_one, coeff_C, if_neg one_ne_zero, mul_one,
      add_zero] at h1
    rw [coeff_add, coeff_C_mul, coeff_X_zero, coeff_C, if_pos rfl, mul_zero,
      zero_add] at h0
    apply isUnit_of_dvd_one
    rw [← h]
    exact dvd_add (dvd_mul_of_dvd_left h1 u) (dvd_mul_of_dvd_left h0 v)
  rw [Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim]
  apply Polynomial.irreducible_of_degree_eq_one
  rw [Polynomial.degree_map_eq_of_injective (Int.castRingHom ℚ).injective_int]
  exact Polynomial.degree_linear ha

lemma prime_dvd_prod_eval {q : ℤ} (hq : Prime q) (n : ℤ) :
    ∀ s : Finset (Polynomial ℤ), q ∣ ∏ f ∈ s, f.eval n → ∃ f ∈ s, q ∣ f.eval n := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro h
    rw [Finset.prod_empty] at h
    exact absurd (isUnit_of_dvd_one h) hq.2.1
  | @insert a s ha ih =>
    intro h
    rw [Finset.prod_insert ha] at h
    rcases hq.2.2 _ _ h with h | h
    · exact ⟨a, Finset.mem_insert_self _ _, h⟩
    · obtain ⟨f, hf, hd⟩ := ih h
      exact ⟨f, Finset.mem_insert_of_mem hf, hd⟩

theorem main : Hypothesis → Result := by
  classical
  intro H
  unfold Hypothesis at H
  have hmem : ∀ f, f ∈ ({C 10 * X + C 1, C 15 * X + C 2, C 6 * X + C 1} :
      Finset (Polynomial ℤ)) ↔
      f = C 10 * X + C 1 ∨ f = C 15 * X + C 2 ∨ f = C 6 * X + C 1 := by
    intro f
    simp only [Finset.mem_insert, Finset.mem_singleton]
  have hirr : ∀ f ∈ ({C 10 * X + C 1, C 15 * X + C 2, C 6 * X + C 1} :
      Finset (Polynomial ℤ)), Irreducible f ∧ 0 < f.leadingCoeff := by
    intro f hf
    rcases (hmem f).mp hf with rfl | rfl | rfl
    · exact ⟨lin_irred 10 1 0 1 (by norm_num) (by norm_num),
        by rw [leadingCoeff_linear (by norm_num : (10:ℤ) ≠ 0)]; norm_num⟩
    · exact ⟨lin_irred 15 2 1 (-7) (by norm_num) (by norm_num),
        by rw [leadingCoeff_linear (by norm_num : (15:ℤ) ≠ 0)]; norm_num⟩
    · exact ⟨lin_irred 6 1 0 1 (by norm_num) (by norm_num),
        by rw [leadingCoeff_linear (by norm_num : (6:ℤ) ≠ 0)]; norm_num⟩
  have hfix : ∀ p : ℕ, p.Prime → ∃ n : ℤ, ¬ ((p : ℤ) ∣
      (∏ f ∈ ({C 10 * X + C 1, C 15 * X + C 2, C 6 * X + C 1} :
        Finset (Polynomial ℤ)), f).eval n) := by
    intro p hp
    have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    by_cases h2 : p = 2
    · refine ⟨1, ?_⟩
      intro hd
      rw [Polynomial.eval_prod] at hd
      obtain ⟨f, hf, hdf⟩ := prime_dvd_prod_eval hpz 1 _ hd
      subst h2
      rcases (hmem f).mp hf with rfl | rfl | rfl <;> (norm_num at hdf <;> omega)
    · refine ⟨0, ?_⟩
      intro hd
      rw [Polynomial.eval_prod] at hd
      obtain ⟨f, hf, hdf⟩ := prime_dvd_prod_eval hpz 0 _ hd
      rcases (hmem f).mp hf with rfl | rfl | rfl
      · have h' : (p : ℤ) ∣ 1 := by simpa using hdf
        exact hpz.2.1 (isUnit_of_dvd_one h')
      · have h' : (p : ℤ) ∣ 2 := by simpa using hdf
        have h'' : p ∣ 2 := by exact_mod_cast h'
        exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h'')
      · have h' : (p : ℤ) ∣ 1 := by simpa using hdf
        exact hpz.2.1 (isUnit_of_dvd_one h')
  have hT := H _ hirr hfix
  refine (Set.Infinite.image (f := fun k : ℕ => 30 * k + 3) ?_ hT).mono ?_
  · intro a _ b _ h
    have h' : 30 * a + 3 = 30 * b + 3 := h
    omega
  · rintro m ⟨k, hk, rfl⟩
    have hk' : ∀ f ∈ ({C 10 * X + C 1, C 15 * X + C 2, C 6 * X + C 1} :
        Finset (Polynomial ℤ)), 0 < f.eval (k : ℤ) ∧ Prime (f.eval (k : ℤ)) := hk
    have h1 := (hk' _ (Finset.mem_insert_self _ _)).2
    have h2 := (hk' _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))).2
    have h3 := (hk' _ (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))).2
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X] at h1 h2 h3
    have p1 : Nat.Prime (10 * k + 1) := Nat.prime_iff_prime_int.mpr (by exact_mod_cast h1)
    have p2 : Nat.Prime (15 * k + 2) := Nat.prime_iff_prime_int.mpr (by exact_mod_cast h2)
    have p3 : Nat.Prime (6 * k + 1) := Nat.prime_iff_prime_int.mpr (by exact_mod_cast h3)
    show IsSemiprime (30 * k + 3) ∧ IsSemiprime (30 * k + 3 + 1) ∧
      IsSemiprime (30 * k + 3 + 2)
    exact ⟨⟨3, 10 * k + 1, Nat.prime_three, p1, by ring⟩,
      ⟨2, 15 * k + 2, Nat.prime_two, p2, by ring⟩,
      ⟨5, 6 * k + 1, by norm_num, p3, by ring⟩⟩
