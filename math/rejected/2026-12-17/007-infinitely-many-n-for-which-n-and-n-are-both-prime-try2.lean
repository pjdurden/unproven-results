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
/-- There are infinitely many `n` such that both `σ(n)` and `σ(n²)` are prime,
where `σ` is the sum-of-divisors function. -/
def Result : Prop :=
  Set.Infinite {n : ℕ | (ArithmeticFunction.sigma 1 n).Prime ∧
    (ArithmeticFunction.sigma 1 (n ^ 2)).Prime}

-- @@ Proof
lemma ev3 (x : ℤ) : (Polynomial.cyclotomic 3 ℤ).eval x = x ^ 2 + x + 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [Polynomial.cyclotomic_prime]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Polynomial.eval_add,
    Polynomial.eval_pow, Polynomial.eval_X, pow_zero, pow_one, Polynomial.eval_one]
  ring

lemma ev5 (x : ℤ) :
    (Polynomial.cyclotomic 5 ℤ).eval x = x ^ 4 + x ^ 3 + x ^ 2 + x + 1 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  rw [Polynomial.cyclotomic_prime]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Polynomial.eval_add,
    Polynomial.eval_pow, Polynomial.eval_X, pow_zero, pow_one, Polynomial.eval_one]
  ring

theorem main : Hypothesis → Result := by
  intro H
  classical
  unfold Result
  obtain ⟨S, hS⟩ : ∃ S : Finset (Polynomial ℤ),
      S = {Polynomial.X, Polynomial.cyclotomic 3 ℤ, Polynomial.cyclotomic 5 ℤ} := ⟨_, rfl⟩
  have hmem : ∀ f ∈ S, f = Polynomial.X ∨ f = Polynomial.cyclotomic 3 ℤ ∨
      f = Polynomial.cyclotomic 5 ℤ := by
    intro f hf
    rw [hS] at hf
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hf
  have hirr : ∀ f ∈ S, Irreducible f ∧ 0 < f.leadingCoeff := by
    intro f hf
    rcases hmem f hf with rfl | rfl | rfl
    · exact ⟨Polynomial.irreducible_X, by simp⟩
    · refine ⟨Polynomial.cyclotomic.irreducible (by norm_num), ?_⟩
      rw [(Polynomial.cyclotomic.monic 3 ℤ).leadingCoeff]
      norm_num
    · refine ⟨Polynomial.cyclotomic.irreducible (by norm_num), ?_⟩
      rw [(Polynomial.cyclotomic.monic 5 ℤ).leadingCoeff]
      norm_num
  have hfix : ∀ p : ℕ, p.Prime → ∃ n : ℤ, ¬ ((p : ℤ) ∣ (∏ f ∈ S, f).eval n) := by
    intro p hp
    have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    by_contra hcon
    push_neg at hcon
    have key : ∀ n : ℤ, ∃ f ∈ S, (p : ℤ) ∣ f.eval n := by
      intro n
      have h := hcon n
      rw [Polynomial.eval_prod] at h
      first
        | exact (hpz.dvd_finset_prod_iff _).mp h
        | exact hpz.exists_mem_finset_dvd h
    have h15 : (p : ℤ) ∣ 15 := by
      obtain ⟨f, hf, hd⟩ := key 1
      rcases hmem f hf with rfl | rfl | rfl
      · rw [Polynomial.eval_X] at hd
        exact dvd_trans hd (by norm_num)
      · rw [ev3] at hd
        exact dvd_trans hd (by norm_num)
      · rw [ev5] at hd
        exact dvd_trans hd (by norm_num)
    have h434 : (p : ℤ) ∣ 434 := by
      obtain ⟨f, hf, hd⟩ := key 2
      rcases hmem f hf with rfl | rfl | rfl
      · rw [Polynomial.eval_X] at hd
        exact dvd_trans hd (by norm_num)
      · rw [ev3] at hd
        exact dvd_trans hd (by norm_num)
      · rw [ev5] at hd
        exact dvd_trans hd (by norm_num)
    have h1 : (p : ℤ) ∣ 1 := by
      have e : (1 : ℤ) = 29 * 15 - 434 := by norm_num
      rw [e]
      exact dvd_sub (dvd_mul_of_dvd_right h15 29) h434
    exact hpz.not_dvd_one h1
  have hA := H S hirr hfix
  have hi : Set.InjOn (fun n : ℕ => n ^ 2)
      {n : ℕ | ∀ f ∈ S, 0 < f.eval (n : ℤ) ∧ Prime (f.eval (n : ℤ))} := by
    intro a _ b _ h
    exact Nat.pow_left_injective (by norm_num) h
  have hIm : ((fun n : ℕ => n ^ 2) ''
      {n : ℕ | ∀ f ∈ S, 0 < f.eval (n : ℤ) ∧ Prime (f.eval (n : ℤ))}).Infinite :=
    Set.Infinite.image hi hA
  refine Set.Infinite.mono ?_ hIm
  rintro m ⟨a, ha, rfl⟩
  have ha' : ∀ f ∈ S, 0 < f.eval (a : ℤ) ∧ Prime (f.eval (a : ℤ)) := ha
  show Nat.Prime (ArithmeticFunction.sigma 1 (a ^ 2)) ∧
    Nat.Prime (ArithmeticFunction.sigma 1 ((a ^ 2) ^ 2))
  have hX := ha' Polynomial.X (by rw [hS]; simp)
  have h3 := ha' (Polynomial.cyclotomic 3 ℤ) (by rw [hS]; simp)
  have h5 := ha' (Polynomial.cyclotomic 5 ℤ) (by rw [hS]; simp)
  rw [Polynomial.eval_X] at hX
  rw [ev3] at h3
  rw [ev5] at h5
  have hap : a.Prime := Nat.prime_iff_prime_int.mpr hX.2
  refine ⟨?_, ?_⟩
  · rw [Nat.prime_iff_prime_int]
    have e : ((ArithmeticFunction.sigma 1 (a ^ 2) : ℕ) : ℤ) = (a : ℤ) ^ 2 + a + 1 := by
      rw [ArithmeticFunction.sigma_one_apply_prime_pow hap]
      push_cast [Finset.sum_range_succ, Finset.sum_range_zero] <;> ring
    rw [e]
    exact h3.2
  · rw [show (a ^ 2) ^ 2 = a ^ 4 by ring, Nat.prime_iff_prime_int]
    have e : ((ArithmeticFunction.sigma 1 (a ^ 4) : ℕ) : ℤ) =
        (a : ℤ) ^ 4 + a ^ 3 + a ^ 2 + a + 1 := by
      rw [ArithmeticFunction.sigma_one_apply_prime_pow hap]
      push_cast [Finset.sum_range_succ, Finset.sum_range_zero] <;> ring
    rw [e]
    exact h5.2
