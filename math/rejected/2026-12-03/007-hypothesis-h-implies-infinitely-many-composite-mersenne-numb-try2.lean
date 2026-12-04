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
/-- There are infinitely many primes `p` for which the Mersenne number `2 ^ p - 1` is
not prime. -/
def Result : Prop :=
  Set.Infinite {p : ℕ | p.Prime ∧ ¬ (2 ^ p - 1).Prime}

-- @@ Proof
def fA : Polynomial ℤ := Polynomial.C (4 : ℤ) * Polynomial.X + Polynomial.C 3

def fB : Polynomial ℤ := Polynomial.C (8 : ℤ) * Polynomial.X + Polynomial.C 7

lemma wild_hab (a b : ℤ) (h : a - b = 1) : ∀ c : ℤ, c ∣ a → c ∣ b → IsUnit c := by
  intro c ha hb
  have hd := dvd_sub ha hb
  rw [h] at hd
  exact isUnit_iff_dvd_one.mpr hd

lemma wild_irr_lin (a b : ℤ) (ha : a ≠ 0) (hab : ∀ c : ℤ, c ∣ a → c ∣ b → IsUnit c) :
    Irreducible (Polynomial.C a * Polynomial.X + Polynomial.C b) := by
  have hdeg : (Polynomial.C a * Polynomial.X + Polynomial.C b).natDegree = 1 :=
    Polynomial.natDegree_linear ha
  have hf0 : Polynomial.C a * Polynomial.X + Polynomial.C b ≠ 0 := by
    intro h
    rw [h, Polynomial.natDegree_zero] at hdeg
    omega
  refine ⟨?_, ?_⟩
  · intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro u v huv
    have hu0 : u ≠ 0 := by
      rintro rfl
      rw [zero_mul] at huv
      exact hf0 huv
    have hv0 : v ≠ 0 := by
      rintro rfl
      rw [mul_zero] at huv
      exact hf0 huv
    have hd := Polynomial.natDegree_mul hu0 hv0
    rw [← huv, hdeg] at hd
    have hcase : u.natDegree = 0 ∨ v.natDegree = 0 := by omega
    rcases hcase with h0 | h0
    · left
      obtain ⟨c, rfl⟩ : ∃ c, u = Polynomial.C c :=
        ⟨_, Polynomial.eq_C_of_natDegree_eq_zero h0⟩
      have h1 : a = c * v.coeff 1 := by
        have hc := congrArg (fun q : Polynomial ℤ => q.coeff 1) huv
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
          Polynomial.coeff_C] at hc
        norm_num at hc
        linarith
      have h2 : b = c * v.coeff 0 := by
        have hc := congrArg (fun q : Polynomial ℤ => q.coeff 0) huv
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
          Polynomial.coeff_C] at hc
        norm_num at hc
        linarith
      exact Polynomial.isUnit_C.mpr (hab c ⟨_, h1⟩ ⟨_, h2⟩)
    · right
      obtain ⟨c, rfl⟩ : ∃ c, v = Polynomial.C c :=
        ⟨_, Polynomial.eq_C_of_natDegree_eq_zero h0⟩
      have h1 : a = u.coeff 1 * c := by
        have hc := congrArg (fun q : Polynomial ℤ => q.coeff 1) huv
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_mul_C,
          Polynomial.coeff_X, Polynomial.coeff_C] at hc
        norm_num at hc
        linarith
      have h2 : b = u.coeff 0 * c := by
        have hc := congrArg (fun q : Polynomial ℤ => q.coeff 0) huv
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_mul_C,
          Polynomial.coeff_X, Polynomial.coeff_C] at hc
        norm_num at hc
        linarith
      exact Polynomial.isUnit_C.mpr
        (hab c (Dvd.intro_left _ h1.symm) (Dvd.intro_left _ h2.symm))

lemma wild_pow_bound (k : ℕ) : 2 * (k + 4) + 3 ≤ 2 ^ (k + 4) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [show k + 1 + 4 = (k + 4) + 1 by omega, pow_succ]
    omega

lemma wild_two_pow_dvd (m : ℕ) (hq : (2 * m + 1).Prime) (h8 : (2 * m + 1) % 8 = 7) :
    (2 * m + 1) ∣ 2 ^ m - 1 := by
  haveI := Fact.mk hq
  have hne : (2 * m + 1) ≠ 2 := by omega
  have hsq : IsSquare (2 : ZMod (2 * m + 1)) :=
    (ZMod.exists_sq_eq_two_iff (p := 2 * m + 1) hne).mpr (Or.inr h8)
  have h2 : (2 : ZMod (2 * m + 1)) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod (2 * m + 1)) = 0 := by exact_mod_cast h
    have hd : 2 * m + 1 ∣ 2 := by
      first
        | exact (CharP.cast_eq_zero_iff (ZMod (2 * m + 1)) (2 * m + 1) 2).mp h'
        | exact (CharP.cast_eq_zero_iff _ _ _).mp h'
        | exact (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp h'
        | exact (ZMod.natCast_eq_zero_iff_dvd _ _).mp h'
    have hle := Nat.le_of_dvd (by norm_num) hd
    omega
  have he := (ZMod.euler_criterion (p := 2 * m + 1) h2).mp hsq
  have hdiv : (2 * m + 1) / 2 = m := by omega
  rw [hdiv] at he
  have h1 : 1 ≤ 2 ^ m := by
    first
      | exact Nat.one_le_two_pow
      | exact Nat.succ_le_of_lt (by positivity)
  have hcast : ((2 ^ m - 1 : ℕ) : ZMod (2 * m + 1)) = 0 := by
    rw [Nat.cast_sub h1]
    push_cast
    first
      | rw [he, sub_self]
      | simp [he]
  first
    | exact (CharP.cast_eq_zero_iff (ZMod (2 * m + 1)) (2 * m + 1) (2 ^ m - 1)).mp hcast
    | exact (CharP.cast_eq_zero_iff _ _ _).mp hcast
    | exact (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp hcast
    | exact (ZMod.natCast_eq_zero_iff_dvd _ _).mp hcast

lemma wild_composite (m : ℕ) (hm : 3 < m) (hq : (2 * m + 1).Prime)
    (h8 : (2 * m + 1) % 8 = 7) : ¬ (2 ^ m - 1).Prime := by
  intro hM
  have hd := wild_two_pow_dvd m hq h8
  rcases hM.eq_one_or_self_of_dvd _ hd with h | h
  · omega
  · have hb := wild_pow_bound (m - 4)
    rw [show m - 4 + 4 = m by omega] at hb
    omega

theorem main : Hypothesis → Result := by
  intro H
  classical
  unfold Hypothesis at H
  have hAB : fA ≠ fB := by
    intro h
    have h0 := congrArg (Polynomial.eval (0 : ℤ)) h
    simp [fA, fB] at h0
  have hirr : ∀ f ∈ ({fA, fB} : Finset (Polynomial ℤ)),
      Irreducible f ∧ 0 < f.leadingCoeff := by
    intro f hf
    rw [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl
    · refine ⟨wild_irr_lin 4 3 (by norm_num) (wild_hab 4 3 (by norm_num)), ?_⟩
      show 0 < (Polynomial.C (4 : ℤ) * Polynomial.X + Polynomial.C 3).leadingCoeff
      rw [Polynomial.leadingCoeff_linear (by norm_num : (4 : ℤ) ≠ 0)]
      norm_num
    · refine ⟨wild_irr_lin 8 7 (by norm_num) (wild_hab 8 7 (by norm_num)), ?_⟩
      show 0 < (Polynomial.C (8 : ℤ) * Polynomial.X + Polynomial.C 7).leadingCoeff
      rw [Polynomial.leadingCoeff_linear (by norm_num : (8 : ℤ) ≠ 0)]
      norm_num
  have hev : ∀ n : ℤ, (∏ f ∈ ({fA, fB} : Finset (Polynomial ℤ)), f).eval n
      = (4 * n + 3) * (8 * n + 7) := by
    intro n
    rw [Finset.prod_pair hAB]
    simp [fA, fB] <;> ring
  have hfix : ∀ p : ℕ, p.Prime → ∃ n : ℤ,
      ¬ ((p : ℤ) ∣ (∏ f ∈ ({fA, fB} : Finset (Polynomial ℤ)), f).eval n) := by
    intro p hp
    by_cases h21 : (p : ℤ) ∣ 21
    · refine ⟨2, ?_⟩
      rw [hev]
      intro h
      have h' : (p : ℤ) ∣ 1 := by
        have e : (1 : ℤ) = (4 * 2 + 3) * (8 * 2 + 7) - 12 * 21 := by norm_num
        rw [e]
        exact dvd_sub h (dvd_mul_of_dvd_right h21 12)
      have h'' : p ∣ 1 := by exact_mod_cast h'
      have hp1 := Nat.dvd_one.mp h''
      have hlt := hp.one_lt
      omega
    · refine ⟨0, ?_⟩
      rw [hev]
      intro h
      apply h21
      have e : (21 : ℤ) = (4 * 0 + 3) * (8 * 0 + 7) := by norm_num
      rw [e]
      exact h
  have hT := H {fA, fB} hirr hfix
  have key : ∀ N : ℕ, ∃ n : ℕ, N < n ∧ ∀ f ∈ ({fA, fB} : Finset (Polynomial ℤ)),
      0 < f.eval (n : ℤ) ∧ Prime (f.eval (n : ℤ)) := by
    intro N
    by_contra hcon
    refine hT ((Set.finite_Iic N).subset ?_)
    intro n hn
    rw [Set.mem_Iic]
    by_contra hlt
    exact hcon ⟨n, by omega, hn⟩
  unfold Result
  intro hfin
  obtain ⟨N, hN⟩ := hfin.bddAbove
  obtain ⟨n, hNn, hn⟩ := key N
  have hA := (hn fA (Finset.mem_insert_self _ _)).2
  have hB := (hn fB (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).2
  have eA : fA.eval (n : ℤ) = ((4 * n + 3 : ℕ) : ℤ) := by
    simp [fA] <;> first | omega | ring | (push_cast; ring)
  have eB : fB.eval (n : ℤ) = ((2 * (4 * n + 3) + 1 : ℕ) : ℤ) := by
    simp [fB] <;> first | omega | ring | (push_cast; ring)
  rw [eA] at hA
  rw [eB] at hB
  have hp : (4 * n + 3).Prime := Nat.prime_iff_prime_int.mpr hA
  have hq : (2 * (4 * n + 3) + 1).Prime := Nat.prime_iff_prime_int.mpr hB
  have hmem : 4 * n + 3 ∈ {p : ℕ | p.Prime ∧ ¬ (2 ^ p - 1).Prime} := by
    show (4 * n + 3).Prime ∧ ¬ (2 ^ (4 * n + 3) - 1).Prime
    exact ⟨hp, wild_composite (4 * n + 3) (by omega) hq (by omega)⟩
  have hle := mem_upperBounds.mp hN (4 * n + 3) hmem
  omega
