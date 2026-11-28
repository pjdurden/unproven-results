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
/-- There are infinitely many primes `p` such that the Mersenne number `2 ^ p - 1` is not prime. -/
def Result : Prop := Set.Infinite {p : ℕ | p.Prime ∧ ¬ (2 ^ p - 1).Prime}

-- @@ Proof
open Polynomial

lemma lin_coeff1 (a b : ℤ) : (C a * X + C b : ℤ[X]).coeff 1 = a := by
  first
    | (rw [coeff_add, coeff_C_mul_X, coeff_C]; simp)
    | (rw [coeff_add, coeff_C_mul_X, coeff_C_succ]; simp)
    | simp [coeff_C]

lemma lin_coeff0 (a b : ℤ) : (C a * X + C b : ℤ[X]).coeff 0 = b := by
  first
    | (rw [coeff_add, coeff_C_mul_X, coeff_C]; simp)
    | (rw [coeff_add, coeff_C_mul_X, coeff_C_zero]; simp)
    | simp [coeff_C]

lemma lin_good (a b : ℤ) (ha : 0 < a) (hab : ∀ c : ℤ, c ∣ a → c ∣ b → c ∣ 1) :
    Irreducible (C a * X + C b) ∧ 0 < (C a * X + C b).leadingCoeff := by
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hdeg : (C a * X + C b).natDegree = 1 := by
    rw [natDegree_add_C, natDegree_C_mul_X a ha0]
  have hlc : 0 < (C a * X + C b).leadingCoeff := by
    first
      | (rw [Polynomial.leadingCoeff, hdeg, lin_coeff1]; exact ha)
      | (unfold Polynomial.leadingCoeff; rw [hdeg, lin_coeff1]; exact ha)
      | (rw [leadingCoeff_linear ha0]; exact ha)
  refine ⟨⟨?_, ?_⟩, hlc⟩
  · intro hu
    obtain ⟨g, hg⟩ := hu.exists_right_inv
    have hg0 : g ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hg
      exact zero_ne_one hg
    have hf0 : C a * X + C b ≠ 0 := by
      intro h
      rw [h] at hdeg
      simp at hdeg
    have := natDegree_mul hf0 hg0
    rw [hg, natDegree_one, hdeg] at this
    omega
  · intro f g hfg
    have hf0 : f ≠ 0 := by
      rintro rfl
      rw [zero_mul] at hfg
      rw [hfg] at hdeg
      simp at hdeg
    have hg0 : g ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hfg
      rw [hfg] at hdeg
      simp at hdeg
    have hsum : f.natDegree + g.natDegree = 1 := by
      rw [← natDegree_mul hf0 hg0, ← hfg, hdeg]
    have key : ∀ u v : ℤ[X], C a * X + C b = u * v → u.natDegree = 0 → IsUnit u := by
      intro u v huv hu0
      have hC := eq_C_of_natDegree_eq_zero hu0
      have hd : C (u.coeff 0) ∣ C a * X + C b := ⟨v, by rw [huv, ← hC]⟩
      rw [C_dvd_iff_dvd_coeff] at hd
      have h1 := hd 1
      have h0 := hd 0
      rw [lin_coeff1] at h1
      rw [lin_coeff0] at h0
      rw [hC, isUnit_C]
      exact isUnit_of_dvd_one (hab _ h1 h0)
    have : f.natDegree = 0 ∨ g.natDegree = 0 := by omega
    rcases this with h | h
    · exact Or.inl (key f g hfg h)
    · exact Or.inr (key g f (by rw [hfg, mul_comm]) h)

lemma mersenne_dvd (p q : ℕ) (hq : q.Prime) (hq8 : q % 8 = 7) (hpq : q = 2 * p + 1) :
    q ∣ 2 ^ p - 1 := by
  have := Fact.mk hq
  have hq2 : q ≠ 2 := by omega
  have hsq : IsSquare (2 : ZMod q) := (ZMod.exists_sq_eq_two_iff hq2).mpr (Or.inr hq8)
  obtain ⟨x, hx⟩ := hsq
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
    rw [CharP.cast_eq_zero_iff (ZMod q) q] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  have hx0 : x ≠ 0 := by
    rintro rfl
    apply h2ne
    rw [hx, mul_zero]
  have hferm : x ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx0
  have hpow : (2 : ZMod q) ^ p = 1 := by
    rw [hx, ← pow_two, ← pow_mul, show 2 * p = q - 1 by omega, hferm]
  have h1 : 1 ≤ 2 ^ p := Nat.one_le_two_pow
  have hcast : ((2 ^ p - 1 : ℕ) : ZMod q) = 0 := by
    rw [Nat.cast_sub h1]
    push_cast
    rw [hpow, sub_self]
  exact (CharP.cast_eq_zero_iff (ZMod q) q _).mp hcast

lemma inf_aux (T : Set ℕ) (hT : T.Infinite) (P : ℕ → Prop)
    (hP : ∀ n ∈ T, n ≠ 0 → P (4 * n + 3)) : {m : ℕ | P m}.Infinite := by
  have hT' : (T \ {0}).Infinite := hT.diff (Set.finite_singleton 0)
  have hinj : Set.InjOn (fun n : ℕ => 4 * n + 3) (T \ {0}) := by
    intro x _ y _ hxy
    have h' : 4 * x + 3 = 4 * y + 3 := hxy
    omega
  have himg : ((fun n : ℕ => 4 * n + 3) '' (T \ {0})).Infinite :=
    Set.Infinite.image hinj hT'
  refine Set.Infinite.mono ?_ himg
  rintro _ ⟨n, ⟨hn, hn0⟩, rfl⟩
  exact hP n hn (by simpa using hn0)

theorem main : Hypothesis → Result := by
  intro H
  have hne : (C 4 * X + C 3 : ℤ[X]) ≠ C 8 * X + C 7 := by
    intro h
    have := congrArg (fun r : ℤ[X] => r.coeff 0) h
    simp only [lin_coeff0] at this
    norm_num at this
  have hS : ∀ f ∈ ({C 4 * X + C 3, C 8 * X + C 7} : Finset ℤ[X]),
      Irreducible f ∧ 0 < f.leadingCoeff := by
    intro f hf
    rw [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl
    · exact lin_good 4 3 (by norm_num) (fun c h4 h3 => by simpa using dvd_sub h4 h3)
    · exact lin_good 8 7 (by norm_num) (fun c h8 h7 => by simpa using dvd_sub h8 h7)
  have hfix : ∀ p : ℕ, p.Prime → ∃ n : ℤ,
      ¬ ((p : ℤ) ∣ (∏ f ∈ ({C 4 * X + C 3, C 8 * X + C 7} : Finset ℤ[X]), f).eval n) := by
    intro p hp
    refine ⟨-1, ?_⟩
    have hev : (∏ f ∈ ({C 4 * X + C 3, C 8 * X + C 7} : Finset ℤ[X]), f).eval (-1) = 1 := by
      rw [Finset.prod_pair hne]
      norm_num [eval_mul]
    rw [hev]
    exact (Nat.prime_iff_prime_int.mp hp).not_dvd_one
  show Set.Infinite {p : ℕ | p.Prime ∧ ¬ (2 ^ p - 1).Prime}
  refine inf_aux _ (H _ hS hfix) (fun p => p.Prime ∧ ¬ (2 ^ p - 1).Prime) ?_
  intro n hn hn0
  have hfP := (hn (C 4 * X + C 3) (Finset.mem_insert_self _ _)).2
  have hfQ := (hn (C 8 * X + C 7) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).2
  have hP : (4 * n + 3).Prime := by
    rw [Nat.prime_iff_prime_int]
    push_cast
    simpa using hfP
  have hQ : (8 * n + 7).Prime := by
    rw [Nat.prime_iff_prime_int]
    push_cast
    simpa using hfQ
  have hdvd : 8 * n + 7 ∣ 2 ^ (4 * n + 3) - 1 :=
    mersenne_dvd (4 * n + 3) (8 * n + 7) hQ (by omega) (by omega)
  refine ⟨hP, fun hM => ?_⟩
  rcases hM.eq_one_or_self_of_dvd _ hdvd with h | h
  · omega
  · have h1 : 4 * n + 1 < 2 ^ (4 * n + 1) := by
      first
        | exact Nat.lt_two_pow_self
        | exact Nat.lt_two_pow_self _
        | exact Nat.lt_two_pow _
        | exact Nat.lt_pow_self (by norm_num) _
    have h2 : 2 ^ (4 * n + 3) = 4 * 2 ^ (4 * n + 1) := by
      first
        | ring
        | (rw [show 4 * n + 3 = (4 * n + 1) + 2 by ring, pow_add]; ring)
    rw [h2] at h
    generalize 2 ^ (4 * n + 1) = A at h1 h
    omega
