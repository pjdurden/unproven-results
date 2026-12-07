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
def Result : Prop := Set.Infinite {n : ℕ | Nat.totient n = Nat.totient (n + 2)}

-- @@ Proof
open Polynomial

def twiceOdd (n : ℕ) : ℕ := 2 * (2 * n - 1)

def goodSet : Set ℕ :=
  {n : ℕ | ∀ f ∈ ({X, C 2 * X - 1} : Finset ℤ[X]), 0 < f.eval (n : ℤ) ∧ Prime (f.eval (n : ℤ))}

lemma twiceOdd_inj : Function.Injective twiceOdd := by
  intro a b h
  unfold twiceOdd at h
  omega

lemma prim_lin : (C 2 * X - 1 : ℤ[X]).IsPrimitive := by
  intro r hr
  have h0 : r ∣ -1 := by
    simpa using (Polynomial.C_dvd_iff_dvd_coeff r _).mp hr 0
  exact isUnit_of_dvd_one ((dvd_neg).mp h0)

lemma irr_lin : Irreducible (C 2 * X - 1 : ℤ[X]) := by
  rw [Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map (K := ℚ) prim_lin]
  apply Polynomial.irreducible_of_degree_eq_one
  rw [Polynomial.degree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int]
  compute_degree!

lemma lc_lin : 0 < (C 2 * X - 1 : ℤ[X]).leadingCoeff := by
  have hd : (C 2 * X - 1 : ℤ[X]).natDegree = 1 := by compute_degree!
  unfold Polynomial.leadingCoeff
  rw [hd]
  simp [Polynomial.coeff_one]

lemma totient_twiceOdd (n : ℕ) (hn : n.Prime) (hq : (2 * n - 1).Prime) (hn2 : n ≠ 2) :
    Nat.totient (twiceOdd n) = Nat.totient (twiceOdd n + 2) := by
  have h2 := hn.two_le
  unfold twiceOdd
  have hq2 : 2 * n - 1 ≠ 2 := by omega
  have hc1 : Nat.Coprime 2 (2 * n - 1) :=
    (Nat.coprime_primes Nat.prime_two hq).mpr (Ne.symm hq2)
  have hc2 : Nat.Coprime (2 ^ 2) n :=
    Nat.Coprime.pow_left 2 ((Nat.coprime_primes Nat.prime_two hn).mpr (Ne.symm hn2))
  rw [show 2 * (2 * n - 1) + 2 = 2 ^ 2 * n by
    rw [show (2:ℕ) ^ 2 = 4 by norm_num]; omega]
  rw [Nat.totient_mul hc1, Nat.totient_mul hc2, Nat.totient_prime hq, Nat.totient_prime hn,
    Nat.totient_prime_pow Nat.prime_two (by norm_num : 0 < 2), Nat.totient_prime Nat.prime_two]
  norm_num <;> omega

theorem main : Hypothesis → Result := by
  intro H
  unfold Hypothesis at H
  unfold Result
  have hne : (X : ℤ[X]) ≠ C 2 * X - 1 := by
    intro h
    have h0 := congrArg (Polynomial.eval (0:ℤ)) h
    simp at h0
  have hS1 : ∀ f ∈ ({X, C 2 * X - 1} : Finset ℤ[X]), Irreducible f ∧ 0 < f.leadingCoeff := by
    intro f hf
    rw [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl
    · exact ⟨Polynomial.prime_X.irreducible, by simp⟩
    · exact ⟨irr_lin, lc_lin⟩
  have hS2 : ∀ p : ℕ, p.Prime →
      ∃ n : ℤ, ¬ ((p : ℤ) ∣ (∏ f ∈ ({X, C 2 * X - 1} : Finset ℤ[X]), f).eval n) := by
    intro p hp
    refine ⟨1, ?_⟩
    rw [Finset.prod_pair hne]
    have h1 : (X * (C 2 * X - 1) : ℤ[X]).eval 1 = 1 := by simp
    rw [h1]
    intro hd
    have h2 : (p : ℤ) ∣ ((1 : ℕ) : ℤ) := by simpa using hd
    rw [Int.natCast_dvd_natCast, Nat.dvd_one] at h2
    exact hp.one_lt.ne' h2
  have hinf : goodSet.Infinite := H _ hS1 hS2
  have hB := hinf.diff (Set.finite_singleton 2)
  have hinj : Set.InjOn twiceOdd (goodSet \ {2}) := by
    intro a _ b _ h
    exact twiceOdd_inj h
  have himg : (twiceOdd '' (goodSet \ {2})).Infinite := (Set.infinite_image_iff hinj).mpr hB
  refine Set.Infinite.mono ?_ himg
  rintro m ⟨n, ⟨hnA, hn2⟩, rfl⟩
  have hnA' : ∀ f ∈ ({X, C 2 * X - 1} : Finset ℤ[X]),
      0 < f.eval (n : ℤ) ∧ Prime (f.eval (n : ℤ)) := hnA
  have hmemX : (X : ℤ[X]) ∈ ({X, C 2 * X - 1} : Finset ℤ[X]) := Finset.mem_insert_self _ _
  have hmemL : (C 2 * X - 1 : ℤ[X]) ∈ ({X, C 2 * X - 1} : Finset ℤ[X]) :=
    Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have heX : (X : ℤ[X]).eval (n : ℤ) = (n : ℤ) := by rw [eval_X]
  have heL : (C 2 * X - 1 : ℤ[X]).eval (n : ℤ) = 2 * (n : ℤ) - 1 := by
    rw [eval_sub, eval_mul, eval_C, eval_X, eval_one]
  have hp1 : Prime (n : ℤ) := by
    rw [← heX]; exact (hnA' _ hmemX).2
  have hq1 : Prime (2 * (n : ℤ) - 1) := by
    rw [← heL]; exact (hnA' _ hmemL).2
  have hn : n.Prime := Nat.prime_iff_prime_int.mpr hp1
  have h2 := hn.two_le
  have hcast : ((2 * n - 1 : ℕ) : ℤ) = 2 * (n : ℤ) - 1 := by omega
  have hq : (2 * n - 1).Prime := Nat.prime_iff_prime_int.mpr (by rw [hcast]; exact hq1)
  have hn2' : n ≠ 2 := by simpa using hn2
  exact totient_twiceOdd n hn hq hn2'
