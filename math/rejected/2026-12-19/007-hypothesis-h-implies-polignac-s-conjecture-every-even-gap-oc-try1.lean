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
/-- Polignac's conjecture: for every positive `k` there are infinitely many primes `p`
with `p + 2k` also prime. -/
def Result : Prop :=
  ∀ k : ℕ, 0 < k → Set.Infinite {p : ℕ | p.Prime ∧ (p + 2 * k).Prime}

-- @@ Proof
open Polynomial Classical in
theorem main : Hypothesis → Result := by
  intro H k hk
  have hne : (X - C (0:ℤ) : Polynomial ℤ) ≠ X - C (-(2 * (k:ℤ))) := by
    intro h
    have := congrArg (Polynomial.eval (0:ℤ)) h
    simp only [eval_sub, eval_X, eval_C] at this
    omega
  have hval : ∀ n : ℤ,
      (∏ f ∈ ({X - C (0:ℤ), X - C (-(2 * (k:ℤ)))} : Finset (Polynomial ℤ)), f).eval n
        = n * (n + 2 * k) := by
    intro n
    rw [Finset.prod_pair hne, eval_mul, eval_sub, eval_sub, eval_X, eval_C, eval_C]
    ring
  have h1 : ∀ f ∈ ({X - C (0:ℤ), X - C (-(2 * (k:ℤ)))} : Finset (Polynomial ℤ)),
      Irreducible f ∧ 0 < f.leadingCoeff := by
    intro f hf
    rw [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl
    · exact ⟨irreducible_X_sub_C _, by rw [leadingCoeff_X_sub_C]; norm_num⟩
    · exact ⟨irreducible_X_sub_C _, by rw [leadingCoeff_X_sub_C]; norm_num⟩
  have h2 : ∀ p : ℕ, p.Prime → ∃ n : ℤ, ¬ ((p : ℤ) ∣
      (∏ f ∈ ({X - C (0:ℤ), X - C (-(2 * (k:ℤ)))} : Finset (Polynomial ℤ)), f).eval n) := by
    intro p hp
    by_cases h : (p:ℤ) ∣ 1 + 2 * k
    · refine ⟨-1, ?_⟩
      rw [hval]
      intro hd
      have h3 : (p:ℤ) ∣ 2 := by
        have h4 := dvd_add h hd
        have e : (1 + 2 * (k:ℤ)) + -1 * (-1 + 2 * k) = 2 := by ring
        rwa [e] at h4
      have h5 : p ∣ 2 := by exact_mod_cast h3
      have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h5
      subst hp2
      push_cast at h
      omega
    · refine ⟨1, ?_⟩
      rw [hval]
      intro hd
      apply h
      simpa using hd
  have hinf := H _ h1 h2
  refine hinf.mono ?_
  intro n hn
  rw [Set.mem_setOf_eq] at hn ⊢
  have ha := hn (X - C (0:ℤ)) (Finset.mem_insert_self _ _)
  have hb := hn (X - C (-(2 * (k:ℤ))))
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  simp only [eval_sub, eval_X, eval_C, sub_zero] at ha
  simp only [eval_sub, eval_X, eval_C, sub_neg_eq_add] at hb
  refine ⟨Nat.prime_iff_prime_int.mpr ha.2, Nat.prime_iff_prime_int.mpr ?_⟩
  push_cast
  exact hb.2
