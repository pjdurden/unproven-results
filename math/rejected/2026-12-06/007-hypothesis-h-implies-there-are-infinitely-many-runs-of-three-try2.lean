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
def IsSqfreeSemiprime (m : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ m = p * q

def Result : Prop :=
  Set.Infinite {n : ℕ | IsSqfreeSemiprime n ∧ IsSqfreeSemiprime (n + 1) ∧ IsSqfreeSemiprime (n + 2)}

-- @@ Proof
open Polynomial

def P1 : Polynomial ℤ := C 10 * X + C 11
def P2 : Polynomial ℤ := C 15 * X + C 17
def P3 : Polynomial ℤ := C 6 * X + C 7

lemma irr_lin (a b u v : ℤ) (ha : a ≠ 0) (huv : u * a + v * b = 1) :
    Irreducible (C a * X + C b : Polynomial ℤ) := by
  have hdeg : (C a * X + C b : Polynomial ℤ).natDegree = 1 := natDegree_linear ha
  have h1 : (C a * X + C b : Polynomial ℤ).coeff 1 = a := by
    rw [coeff_add, coeff_C_mul, coeff_X_one, coeff_C]
    simp
  have h0 : (C a * X + C b : Polynomial ℤ).coeff 0 = b := by simp
  have key : ∀ g h : Polynomial ℤ, C a * X + C b = g * h → g.natDegree = 0 → IsUnit g := by
    intro g h hgh hg
    obtain ⟨c, rfl⟩ : ∃ c, g = C c := ⟨_, eq_C_of_natDegree_eq_zero hg⟩
    have d1 : c ∣ a := ⟨h.coeff 1, by rw [← h1, hgh, coeff_C_mul]⟩
    have d0 : c ∣ b := ⟨h.coeff 0, by rw [← h0, hgh, coeff_C_mul]⟩
    have hc1 : c ∣ 1 := by
      rw [← huv]
      exact dvd_add (dvd_mul_of_dvd_right d1 u) (dvd_mul_of_dvd_right d0 v)
    exact isUnit_C.mpr (isUnit_of_dvd_one hc1)
  refine irreducible_iff.mpr ⟨?_, ?_⟩
  · intro hu
    have h0' := natDegree_eq_zero_of_isUnit hu
    rw [hdeg] at h0'
    exact one_ne_zero h0'
  · intro g h hgh
    have hg0 : g ≠ 0 := by
      rintro rfl
      rw [zero_mul] at hgh
      rw [hgh, natDegree_zero] at hdeg
      exact zero_ne_one hdeg
    have hh0 : h ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hgh
      rw [hgh, natDegree_zero] at hdeg
      exact zero_ne_one hdeg
    have hsum : g.natDegree + h.natDegree = 1 := by
      rw [← natDegree_mul hg0 hh0, ← hgh, hdeg]
    rcases Nat.eq_zero_or_pos g.natDegree with hg | hg
    · left
      exact key g h hgh hg
    · right
      have hh : h.natDegree = 0 := by omega
      exact key h g (by rw [hgh, mul_comm]) hh

lemma lc_pos (a b : ℤ) (ha : 0 < a) : 0 < (C a * X + C b : Polynomial ℤ).leadingCoeff := by
  rw [leadingCoeff_linear ha.ne']
  exact ha

theorem main : Hypothesis → Result := by
  intro H
  classical
  have hirr : ∀ f ∈ ({P1, P2, P3} : Finset (Polynomial ℤ)),
      Irreducible f ∧ 0 < f.leadingCoeff := by
    intro f hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨irr_lin 10 11 (-1) 1 (by norm_num) (by norm_num), lc_pos 10 11 (by norm_num)⟩
    · exact ⟨irr_lin 15 17 8 (-7) (by norm_num) (by norm_num), lc_pos 15 17 (by norm_num)⟩
    · exact ⟨irr_lin 6 7 (-1) 1 (by norm_num) (by norm_num), lc_pos 6 7 (by norm_num)⟩
  have hfix : ∀ p : ℕ, p.Prime → ∃ n : ℤ,
      ¬ ((p : ℤ) ∣ (∏ f ∈ ({P1, P2, P3} : Finset (Polynomial ℤ)), f).eval n) := by
    intro p hp
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have key : ∀ n : ℤ, (∀ f ∈ ({P1, P2, P3} : Finset (Polynomial ℤ)), ¬ (p : ℤ) ∣ f.eval n) →
        ¬ (p : ℤ) ∣ (∏ f ∈ ({P1, P2, P3} : Finset (Polynomial ℤ)), f).eval n := by
      intro n hn hdiv
      rw [eval_prod] at hdiv
      obtain ⟨f, hf, hdf⟩ := hpZ.exists_mem_finset_dvd hdiv
      exact hn f hf hdf
    by_cases h2 : p = 2
    · refine ⟨0, key 0 ?_⟩
      subst h2
      intro f hf
      simp only [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl | rfl
      · norm_num [P1]
      · norm_num [P2]
      · norm_num [P3]
    · refine ⟨-1, key (-1) ?_⟩
      intro f hf
      simp only [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl | rfl
      · have e : P1.eval (-1 : ℤ) = 1 := by norm_num [P1]
        rw [e]
        exact hpZ.not_dvd_one
      · have e : P2.eval (-1 : ℤ) = 2 := by norm_num [P2]
        rw [e]
        intro hd
        have hd' : p ∣ 2 := by exact_mod_cast hd
        exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd')
      · have e : P3.eval (-1 : ℤ) = 1 := by norm_num [P3]
        rw [e]
        exact hpZ.not_dvd_one
  have hinf := H _ hirr hfix
  have hinj : Set.InjOn (fun k : ℕ => 30 * k + 33)
      {n : ℕ | ∀ f ∈ ({P1, P2, P3} : Finset (Polynomial ℤ)),
        0 < f.eval (n : ℤ) ∧ Prime (f.eval (n : ℤ))} := by
    intro x _ y _ hxy
    have hxy' : 30 * x + 33 = 30 * y + 33 := hxy
    omega
  have himg := hinf.image hinj
  show Set.Infinite
    {n : ℕ | IsSqfreeSemiprime n ∧ IsSqfreeSemiprime (n + 1) ∧ IsSqfreeSemiprime (n + 2)}
  apply himg.mono
  rintro m ⟨k, hk, rfl⟩
  have hk' : ∀ f ∈ ({P1, P2, P3} : Finset (Polynomial ℤ)),
      0 < f.eval (k : ℤ) ∧ Prime (f.eval (k : ℤ)) := hk
  have hp1 : Nat.Prime (10 * k + 11) := by
    have hq := (hk' P1 (by simp)).2
    have e : P1.eval (k : ℤ) = ((10 * k + 11 : ℕ) : ℤ) := by simp [P1]
    rw [e] at hq
    exact Nat.prime_iff_prime_int.mpr hq
  have hp2 : Nat.Prime (15 * k + 17) := by
    have hq := (hk' P2 (by simp)).2
    have e : P2.eval (k : ℤ) = ((15 * k + 17 : ℕ) : ℤ) := by simp [P2]
    rw [e] at hq
    exact Nat.prime_iff_prime_int.mpr hq
  have hp3 : Nat.Prime (6 * k + 7) := by
    have hq := (hk' P3 (by simp)).2
    have e : P3.eval (k : ℤ) = ((6 * k + 7 : ℕ) : ℤ) := by simp [P3]
    rw [e] at hq
    exact Nat.prime_iff_prime_int.mpr hq
  show IsSqfreeSemiprime (30 * k + 33) ∧ IsSqfreeSemiprime (30 * k + 33 + 1) ∧
    IsSqfreeSemiprime (30 * k + 33 + 2)
  exact ⟨⟨3, 10 * k + 11, Nat.prime_three, hp1, by omega, by omega⟩,
    ⟨2, 15 * k + 17, Nat.prime_two, hp2, by omega, by omega⟩,
    ⟨5, 6 * k + 7, Nat.prime_five, hp3, by omega, by omega⟩⟩
