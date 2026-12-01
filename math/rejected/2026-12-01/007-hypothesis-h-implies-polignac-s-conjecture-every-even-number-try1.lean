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
/-- Polignac's conjecture: for every positive integer `k`, there are infinitely many primes `p`
such that `p + 2k` is also prime. -/
def Result : Prop :=
  ∀ k : ℕ, 0 < k → Set.Infinite {p : ℕ | p.Prime ∧ (p + 2 * k).Prime}

-- @@ Proof
open Polynomial

lemma lin_irred (c : ℤ) : Irreducible (X + C c : ℤ[X]) :=
  Polynomial.Monic.irreducible_of_degree_eq_one (degree_X_add_C c) (monic_X_add_C c)

theorem main : Hypothesis → Result := by
  intro H k hk
  have hne : (X + C 0 : ℤ[X]) ≠ X + C (2 * (k : ℤ)) := by
    intro h
    have := congrArg (Polynomial.eval (0 : ℤ)) h
    simp only [eval_add, eval_X, eval_C] at this
    omega
  have hirr : ∀ f ∈ ({X + C 0, X + C (2 * (k : ℤ))} : Finset ℤ[X]),
      Irreducible f ∧ 0 < f.leadingCoeff := by
    intro f hf
    rw [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl
    · exact ⟨lin_irred _, by rw [(monic_X_add_C _).leadingCoeff]; norm_num⟩
    · exact ⟨lin_irred _, by rw [(monic_X_add_C _).leadingCoeff]; norm_num⟩
  have hfix : ∀ p : ℕ, p.Prime → ∃ n : ℤ,
      ¬ ((p : ℤ) ∣ (∏ f ∈ ({X + C 0, X + C (2 * (k : ℤ))} : Finset ℤ[X]), f).eval n) := by
    intro p hp
    rw [Finset.prod_pair hne]
    have hpZ := Nat.prime_iff_prime_int.mp hp
    have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
    by_cases h : (p : ℤ) ∣ 1 + 2 * (k : ℤ)
    · refine ⟨-1, ?_⟩
      simp only [eval_mul, eval_add, eval_X, eval_C]
      intro hd
      rcases hpZ.dvd_or_dvd hd with h' | h'
      · rw [add_zero] at h'
        exact hpZ.not_dvd_one (dvd_neg.mp h')
      · have h2 : (p : ℤ) ∣ (1 + 2 * (k : ℤ)) - (-1 + 2 * (k : ℤ)) := dvd_sub h h'
        have e : (1 + 2 * (k : ℤ)) - (-1 + 2 * (k : ℤ)) = 2 := by ring
        rw [e] at h2
        have hle : (p : ℤ) ≤ 2 := Int.le_of_dvd (by norm_num) h2
        have hpeq : (p : ℤ) = 2 := by omega
        rw [hpeq] at h
        omega
    · refine ⟨1, ?_⟩
      simp only [eval_mul, eval_add, eval_X, eval_C]
      intro hd
      rcases hpZ.dvd_or_dvd hd with h' | h'
      · rw [add_zero] at h'
        exact hpZ.not_dvd_one h'
      · exact h h'
  have key := H _ hirr hfix
  refine Set.Infinite.mono ?_ key
  intro n hn
  have h1 := hn (X + C 0) (Finset.mem_insert_self _ _)
  have h2 := hn (X + C (2 * (k : ℤ)))
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  simp only [eval_add, eval_X, eval_C, add_zero] at h1 h2
  refine ⟨Nat.prime_iff_prime_int.mpr h1.2, Nat.prime_iff_prime_int.mpr ?_⟩
  have e : ((n + 2 * k : ℕ) : ℤ) = (n : ℤ) + 2 * (k : ℤ) := by push_cast; ring
  rw [e]
  exact h2.2
