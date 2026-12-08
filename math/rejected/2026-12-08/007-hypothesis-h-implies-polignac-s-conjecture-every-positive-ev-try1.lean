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
/-- Polignac's conjecture: every positive even number occurs infinitely often as the
difference of two primes `p` and `p + k`. -/
def Result : Prop :=
  ∀ k : ℕ, 0 < k → Even k → Set.Infinite {p : ℕ | p.Prime ∧ (p + k).Prime}

-- @@ Proof
theorem main : Hypothesis → Result := by
  intro H k hk hke
  have hne : (Polynomial.X : Polynomial ℤ) ≠ Polynomial.X + Polynomial.C (k : ℤ) := by
    intro h
    have h' := congrArg (Polynomial.eval (0 : ℤ)) h
    simp only [Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_C, zero_add] at h'
    omega
  have hS : ∀ f ∈ ({Polynomial.X, Polynomial.X + Polynomial.C (k : ℤ)} : Finset (Polynomial ℤ)),
      Irreducible f ∧ 0 < f.leadingCoeff := by
    intro f hf
    rw [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl
    · refine ⟨?_, ?_⟩
      · simpa using Polynomial.irreducible_X_sub_C (0 : ℤ)
      · rw [Polynomial.monic_X.leadingCoeff]; norm_num
    · refine ⟨?_, ?_⟩
      · have h0 := Polynomial.irreducible_X_sub_C (-(k : ℤ))
        rwa [map_neg, sub_neg_eq_add] at h0
      · rw [(Polynomial.monic_X_add_C _).leadingCoeff]; norm_num
  have hP : ∀ p : ℕ, p.Prime → ∃ n : ℤ, ¬ ((p : ℤ) ∣
      (∏ f ∈ ({Polynomial.X, Polynomial.X + Polynomial.C (k : ℤ)} : Finset (Polynomial ℤ)), f).eval n) := by
    intro p hp
    rw [Finset.prod_pair hne]
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    obtain ⟨m, hm⟩ := hke
    by_cases h1 : (p : ℤ) ∣ 1 + (k : ℤ)
    · refine ⟨2, ?_⟩
      simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_C]
      intro h2
      rcases hpZ.dvd_or_dvd h2 with h3 | h3
      · have h4 : p ∣ 2 := by exact_mod_cast h3
        have h5 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h4
        subst h5
        push_cast at h1
        omega
      · have h4 : (p : ℤ) ∣ 1 := by
          have h6 := dvd_sub h3 h1
          have h7 : (2 + (k : ℤ)) - (1 + (k : ℤ)) = 1 := by ring
          rwa [h7] at h6
        exact hpZ.not_unit (isUnit_of_dvd_one h4)
    · refine ⟨1, ?_⟩
      simpa [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_C] using h1
  have hInf := H _ hS hP
  refine hInf.mono ?_
  intro n hn
  simp only [Set.mem_setOf_eq] at hn ⊢
  have hX := hn Polynomial.X (by simp)
  have hY := hn (Polynomial.X + Polynomial.C (k : ℤ)) (by simp)
  simp only [Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_C] at hX hY
  refine ⟨Nat.prime_iff_prime_int.mpr hX.2, ?_⟩
  exact Nat.prime_iff_prime_int.mpr (by rw [Nat.cast_add n k]; exact hY.2)
