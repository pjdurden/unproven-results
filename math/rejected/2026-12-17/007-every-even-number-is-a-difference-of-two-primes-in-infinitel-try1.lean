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
/-- Polignac's conjecture: for every `k`, infinitely many primes `p` have `p + 2k` prime. -/
def Result : Prop :=
  ∀ k : ℕ, Set.Infinite {p : ℕ | p.Prime ∧ (p + 2 * k).Prime}

-- @@ Proof
lemma exists_dvd_factor {S : Finset (Polynomial ℤ)} {q : ℤ} (hq : Prime q) {n : ℤ}
    (h : q ∣ (∏ f ∈ S, f).eval n) : ∃ f ∈ S, q ∣ f.eval n := by
  rw [Polynomial.eval_prod] at h
  first
  | exact (hq.dvd_finset_prod_iff _).mp h
  | exact hq.exists_mem_finset_dvd h

theorem main : Hypothesis → Result := by
  classical
  intro H
  unfold Hypothesis at H
  unfold Result
  intro k
  obtain ⟨c, hc⟩ : ∃ c : ℤ, c = 2 * (k : ℤ) := ⟨_, rfl⟩
  have hpos : ∀ f ∈ ({Polynomial.X, Polynomial.X + Polynomial.C c} : Finset (Polynomial ℤ)),
      Irreducible f ∧ 0 < f.leadingCoeff := by
    intro f hf
    rw [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl
    · refine ⟨?_, by rw [Polynomial.leadingCoeff_X]; norm_num⟩
      first
      | exact Polynomial.irreducible_X
      | simpa using Polynomial.irreducible_X_sub_C (0 : ℤ)
      | simpa using (Polynomial.prime_X_sub_C (0 : ℤ)).irreducible
    · refine ⟨?_, ?_⟩
      · have e : (Polynomial.X + Polynomial.C c : Polynomial ℤ)
            = Polynomial.X - Polynomial.C (-c) := by
          rw [Polynomial.C_neg, sub_neg_eq_add]
        rw [e]
        first
        | exact Polynomial.irreducible_X_sub_C (-c)
        | exact (Polynomial.prime_X_sub_C (-c)).irreducible
      · first
        | (rw [Polynomial.leadingCoeff_X_add_C]; norm_num)
        | (rw [(Polynomial.monic_X_add_C c).leadingCoeff]; norm_num)
  have hfix : ∀ p : ℕ, p.Prime → ∃ n : ℤ, ¬ ((p : ℤ) ∣
      (∏ f ∈ ({Polynomial.X, Polynomial.X + Polynomial.C c} : Finset (Polynomial ℤ)), f).eval n) := by
    intro p hp
    have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hn1 : ¬ (p : ℤ) ∣ 1 := fun h => hpz.not_unit (isUnit_of_dvd_one h)
    by_cases h : (p : ℤ) ∣ 1 + c
    · refine ⟨-1, fun hdiv => ?_⟩
      obtain ⟨f, hf, hdf⟩ := exists_dvd_factor hpz hdiv
      rw [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl
      · rw [Polynomial.eval_X] at hdf
        exact hn1 (dvd_neg.mp hdf)
      · rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at hdf
        have h2 : (p : ℤ) ∣ 2 := by
          have := dvd_sub h hdf
          rwa [show (1 + c) - (-1 + c) = (2 : ℤ) by ring] at this
        have hc' : (p : ℤ) ∣ c := by
          rw [hc]
          exact dvd_mul_of_dvd_left h2 _
        apply hn1
        have := dvd_sub h hc'
        rwa [show (1 + c) - c = (1 : ℤ) by ring] at this
    · refine ⟨1, fun hdiv => ?_⟩
      obtain ⟨f, hf, hdf⟩ := exists_dvd_factor hpz hdiv
      rw [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl
      · rw [Polynomial.eval_X] at hdf
        exact hn1 hdf
      · rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at hdf
        exact h hdf
  refine Set.Infinite.mono ?_ (H _ hpos hfix)
  intro n hn
  rw [Set.mem_setOf_eq] at hn
  rw [Set.mem_setOf_eq]
  have h1 := hn Polynomial.X (Finset.mem_insert_self _ _)
  have h2 := hn (Polynomial.X + Polynomial.C c)
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  rw [Polynomial.eval_X] at h1
  rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at h2
  have e : (n : ℤ) + c = ((n + 2 * k : ℕ) : ℤ) := by
    rw [hc]
    first
    | norm_cast
    | (push_cast; ring)
    | simp
  rw [e] at h2
  exact ⟨Nat.prime_iff_prime_int.mpr h1.2, Nat.prime_iff_prime_int.mpr h2.2⟩
