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
/-- Polignac's conjecture (non-consecutive form): every even number is the difference of
infinitely many pairs of primes. -/
def Result : Prop :=
  ∀ k : ℕ, Even k → Set.Infinite {p : ℕ | p.Prime ∧ (p + k).Prime}

-- @@ Proof
open Classical in
theorem main : Hypothesis → Result := by
  intro h k hk
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · first
      | simpa using Nat.infinite_setOf_prime
      | (simp only [add_zero, and_self]; exact Nat.infinite_setOf_prime)
  · have hne : (Polynomial.X : Polynomial ℤ) ≠ Polynomial.X + Polynomial.C (k : ℤ) := by
      intro he
      have h0 := congrArg (Polynomial.eval (0 : ℤ)) he
      simp only [Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_C, zero_add] at h0
      omega
    have hS : ∀ f ∈ ({Polynomial.X, Polynomial.X + Polynomial.C (k : ℤ)} :
        Finset (Polynomial ℤ)), Irreducible f ∧ 0 < f.leadingCoeff := by
      intro f hf
      simp only [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl
      · refine ⟨?_, ?_⟩
        · first
            | exact Polynomial.irreducible_X
            | (have hi := Polynomial.irreducible_X_sub_C (0 : ℤ)
               rwa [Polynomial.C_0, sub_zero] at hi)
        · rw [Polynomial.leadingCoeff_X]; norm_num
      · refine ⟨?_, ?_⟩
        · have hi := Polynomial.irreducible_X_sub_C (-(k : ℤ))
          first
            | rwa [Polynomial.C_neg, sub_neg_eq_add] at hi
            | rwa [map_neg, sub_neg_eq_add] at hi
        · rw [Polynomial.leadingCoeff_X_add_C]; norm_num
    have hfix : ∀ p : ℕ, p.Prime → ∃ n : ℤ, ¬ ((p : ℤ) ∣
        (∏ f ∈ ({Polynomial.X, Polynomial.X + Polynomial.C (k : ℤ)} :
          Finset (Polynomial ℤ)), f).eval n) := by
      intro p hp
      have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      by_cases h1 : (p : ℤ) ∣ 1 + (k : ℤ)
      · refine ⟨2, ?_⟩
        simp only [Finset.prod_pair hne, Polynomial.eval_mul, Polynomial.eval_X,
          Polynomial.eval_add, Polynomial.eval_C]
        intro h2
        rcases hp'.dvd_or_dvd h2 with h3 | h3
        · have h4 : p ∣ 2 := by exact_mod_cast h3
          have h5 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h4
          subst h5
          have h6 : 2 ∣ 1 + k := by exact_mod_cast h1
          obtain ⟨m, hm⟩ := hk
          omega
        · have h4 : (p : ℤ) ∣ (2 + (k : ℤ)) - (1 + (k : ℤ)) := dvd_sub h3 h1
          have e : (2 + (k : ℤ)) - (1 + (k : ℤ)) = 1 := by ring
          rw [e] at h4
          exact hp'.not_dvd_one h4
      · refine ⟨1, ?_⟩
        simp only [Finset.prod_pair hne, Polynomial.eval_mul, Polynomial.eval_X,
          Polynomial.eval_add, Polynomial.eval_C]
        rw [one_mul]
        exact h1
    have hA := h _ hS hfix
    refine hA.mono ?_
    intro n hn
    simp only [Set.mem_setOf_eq] at hn ⊢
    have h1 := (hn Polynomial.X (Finset.mem_insert_self _ _)).2
    have h2 := (hn (Polynomial.X + Polynomial.C (k : ℤ))
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).2
    rw [Polynomial.eval_X] at h1
    rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at h2
    refine ⟨Nat.prime_iff_prime_int.mpr h1, Nat.prime_iff_prime_int.mpr ?_⟩
    push_cast
    exact h2
