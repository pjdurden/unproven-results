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
/-- There are infinitely many primes `p` modulo which both `10` and `2` are primitive roots;
equivalently, `1/p` has decimal period `p - 1` and binary period `p - 1`. -/
def Result : Prop :=
  Set.Infinite {p : ℕ | p.Prime ∧ orderOf (10 : ZMod p) = p - 1 ∧ orderOf (2 : ZMod p) = p - 1}

-- @@ Proof
theorem natDeg_lin (a b : ℤ) (ha : a ≠ 0) :
    (Polynomial.C a * Polynomial.X + Polynomial.C b).natDegree = 1 := by
  first
  | exact Polynomial.natDegree_linear ha
  | exact Polynomial.natDegree_eq_of_degree_eq_some (Polynomial.degree_linear ha)

theorem coeff1_lin (a b : ℤ) :
    (Polynomial.C a * Polynomial.X + Polynomial.C b).coeff 1 = a := by
  first
  | (rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
        Polynomial.coeff_C]; simp)
  | (rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]; simp)
  | simp [Polynomial.coeff_C]

theorem lc_lin (a b : ℤ) (ha : a ≠ 0) :
    (Polynomial.C a * Polynomial.X + Polynomial.C b).leadingCoeff = a := by
  rw [Polynomial.leadingCoeff, natDeg_lin a b ha]
  exact coeff1_lin a b

theorem irr_lin (a b : ℤ) (ha : a ≠ 0) (hcop : ∀ d : ℤ, d ∣ a → d ∣ b → IsUnit d) :
    Irreducible (Polynomial.C a * Polynomial.X + Polynomial.C b) := by
  have hdeg : (Polynomial.C a * Polynomial.X + Polynomial.C b).natDegree = 1 := natDeg_lin a b ha
  have hc1 : (Polynomial.C a * Polynomial.X + Polynomial.C b).coeff 1 = a := coeff1_lin a b
  have hc0 : (Polynomial.C a * Polynomial.X + Polynomial.C b).coeff 0 = b := by simp
  have key : ∀ c : ℤ, Polynomial.C c ∣ (Polynomial.C a * Polynomial.X + Polynomial.C b) →
      IsUnit (Polynomial.C c) := by
    intro c hc
    rw [Polynomial.C_dvd_iff_dvd_coeff] at hc
    have h1 := hc 1
    have h0 := hc 0
    rw [hc1] at h1
    rw [hc0] at h0
    first
    | exact (hcop c h1 h0).map Polynomial.C
    | exact Polynomial.isUnit_C.mpr (hcop c h1 h0)
  rw [irreducible_iff]
  refine ⟨?_, ?_⟩
  · intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro g h hgh
    have hg0 : g ≠ 0 := by
      rintro rfl
      rw [zero_mul] at hgh
      rw [hgh] at hdeg
      simp at hdeg
    have hh0 : h ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hgh
      rw [hgh] at hdeg
      simp at hdeg
    have hsum := Polynomial.natDegree_mul hg0 hh0
    rw [← hgh, hdeg] at hsum
    rcases Nat.eq_zero_or_pos g.natDegree with hg | hg
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero hg]
      apply key
      rw [← Polynomial.eq_C_of_natDegree_eq_zero hg, hgh]
      exact dvd_mul_right g h
    · right
      have hh : h.natDegree = 0 := by omega
      rw [Polynomial.eq_C_of_natDegree_eq_zero hh]
      apply key
      rw [← Polynomial.eq_C_of_natDegree_eq_zero hh, hgh]
      exact dvd_mul_left h g

def qPoly : Polynomial ℤ := Polynomial.C 20 * Polynomial.X + Polynomial.C 9
def pPoly : Polynomial ℤ := Polynomial.C 40 * Polynomial.X + Polynomial.C 19

theorem qPoly_eval (x : ℤ) : qPoly.eval x = 20 * x + 9 := by simp [qPoly]
theorem pPoly_eval (x : ℤ) : pPoly.eval x = 40 * x + 19 := by simp [pPoly]

theorem qPoly_ne : qPoly ≠ pPoly := by
  intro h
  have := congrArg (Polynomial.eval (0 : ℤ)) h
  rw [qPoly_eval, pPoly_eval] at this
  norm_num at this

theorem qPoly_irr : Irreducible qPoly := by
  unfold qPoly
  refine irr_lin 20 9 (by norm_num) (fun d h1 h2 => ?_)
  have h : d ∣ 9 * 9 - 4 * 20 := dvd_sub (dvd_mul_of_dvd_left h2 9) (dvd_mul_of_dvd_right h1 4)
  have e : (9 : ℤ) * 9 - 4 * 20 = 1 := by norm_num
  rw [e] at h
  exact isUnit_of_dvd_one h

theorem pPoly_irr : Irreducible pPoly := by
  unfold pPoly
  refine irr_lin 40 19 (by norm_num) (fun d h1 h2 => ?_)
  have h : d ∣ 19 * 19 - 9 * 40 :=
    dvd_sub (dvd_mul_of_dvd_left h2 19) (dvd_mul_of_dvd_right h1 9)
  have e : (19 : ℤ) * 19 - 9 * 40 = 1 := by norm_num
  rw [e] at h
  exact isUnit_of_dvd_one h

theorem qPoly_lc : 0 < qPoly.leadingCoeff := by
  unfold qPoly
  rw [lc_lin 20 9 (by norm_num)]
  norm_num

theorem pPoly_lc : 0 < pPoly.leadingCoeff := by
  unfold pPoly
  rw [lc_lin 40 19 (by norm_num)]
  norm_num

theorem order_of_nonsq {p q : ℕ} [Fact p.Prime] (hq : q.Prime) (hpq : p = 2 * q + 1)
    (a : ZMod p) (hsq : ¬ IsSquare a) (h1 : a ≠ 1) (hm1 : a ≠ -1) :
    orderOf a = p - 1 := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hsq ⟨0, by simp⟩
  have hpow : a ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one ha0
  have hdvd : orderOf a ∣ 2 * q := by
    have := orderOf_dvd_of_pow_eq_one hpow
    rwa [show p - 1 = 2 * q by omega] at this
  have hsq2 : a ^ 2 ≠ 1 := by
    intro h
    have hz : (a - 1) * (a + 1) = 0 := by
      have e : (a - 1) * (a + 1) = a ^ 2 - 1 := by ring
      rw [e, h, sub_self]
    rcases mul_eq_zero.mp hz with h' | h'
    · exact h1 (sub_eq_zero.mp h')
    · exact hm1 (eq_neg_of_add_eq_zero_left h')
  have hq_ne : a ^ q ≠ 1 := by
    intro h
    apply hsq
    have h' : a ^ (p / 2) = 1 := by
      rw [show p / 2 = q by omega]
      exact h
    first
    | exact (ZMod.euler_criterion p ha0).mpr h'
    | exact (ZMod.euler_criterion ha0).mpr h'
  obtain ⟨d1, d2, hd1, hd2, hd⟩ : ∃ d1 d2, d1 ∣ 2 ∧ d2 ∣ q ∧ orderOf a = d1 * d2 := by
    first
    | exact Nat.dvd_mul.mp hdvd
    | exact dvd_mul.mp hdvd
    | exact exists_dvd_and_dvd_of_dvd_mul hdvd
  have hpo : a ^ orderOf a = 1 := pow_orderOf_eq_one a
  rcases (Nat.dvd_prime Nat.prime_two).mp hd1 with e1 | e1 <;>
    rcases (Nat.dvd_prime hq).mp hd2 with e2 | e2 <;>
    rw [hd, e1, e2] at hpo
  · rw [mul_one, pow_one] at hpo
    exact absurd hpo h1
  · rw [one_mul] at hpo
    exact absurd hpo hq_ne
  · rw [mul_one] at hpo
    exact absurd hpo hsq2
  · rw [hd, e1, e2]
    omega

theorem full_reptend_of_safe {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p = 2 * q + 1)
    (hmod : p % 40 = 19) :
    p.Prime ∧ orderOf (10 : ZMod p) = p - 1 ∧ orderOf (2 : ZMod p) = p - 1 := by
  have := Fact.mk hp
  have hne : ∀ m : ℕ, 0 < m → m < p → ((m : ℕ) : ZMod p) ≠ 0 := by
    intro m hm hlt h
    rw [CharP.cast_eq_zero_iff (ZMod p) p] at h
    exact absurd (Nat.le_of_dvd hm h) (by omega)
  have five_ne : (5 : ZMod p) ≠ 0 := by
    have := hne 5 (by norm_num) (by omega)
    simpa using this
  have h2sq : ¬ IsSquare (2 : ZMod p) := by
    rw [ZMod.exists_sq_eq_two_iff (by omega)]
    omega
  have h5sq : IsSquare (5 : ZMod p) := by
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    have h4 : IsSquare ((p : ℕ) : ZMod 5) := by
      rw [← ZMod.natCast_mod, show p % 5 = 4 by omega]
      exact ⟨2, by first | norm_num | decide | rfl⟩
    have hq1 : p ≠ 2 := by omega
    have key : IsSquare (((5 : ℕ)) : ZMod p) := by
      first
      | exact (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := 5) (q := p)
          (by norm_num) hq1).mp h4
      | exact (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (by norm_num : 5 % 4 = 1)
          hq1).mp h4
      | exact (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := 5) (q := p)
          (by norm_num) hq1).mpr h4
    have e : (((5 : ℕ)) : ZMod p) = 5 := by norm_num
    rwa [e] at key
  have h10sq : ¬ IsSquare (10 : ZMod p) := by
    rintro ⟨x, hx⟩
    obtain ⟨y, hy⟩ := h5sq
    apply h2sq
    refine ⟨x / y, ?_⟩
    rw [div_mul_div_comm, ← hx, ← hy, eq_div_iff five_ne]
    norm_num
  have h10_1 : (10 : ZMod p) ≠ 1 := by
    intro h
    apply hne 9 (by norm_num) (by omega)
    push_cast
    linear_combination h
  have h10_m1 : (10 : ZMod p) ≠ -1 := by
    intro h
    apply hne 11 (by norm_num) (by omega)
    push_cast
    linear_combination h
  have h2_1 : (2 : ZMod p) ≠ 1 := by
    intro h
    apply hne 1 (by norm_num) (by omega)
    push_cast
    linear_combination h
  have h2_m1 : (2 : ZMod p) ≠ -1 := by
    intro h
    apply hne 3 (by norm_num) (by omega)
    push_cast
    linear_combination h
  exact ⟨hp, order_of_nonsq hq hpq 10 h10sq h10_1 h10_m1,
    order_of_nonsq hq hpq 2 h2sq h2_1 h2_m1⟩

theorem main : Hypothesis → Result := by
  intro hH
  have hS : ∀ f ∈ ({qPoly, pPoly} : Finset (Polynomial ℤ)),
      Irreducible f ∧ 0 < f.leadingCoeff := by
    intro f hf
    rw [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl
    · exact ⟨qPoly_irr, qPoly_lc⟩
    · exact ⟨pPoly_irr, pPoly_lc⟩
  have hfix : ∀ p : ℕ, p.Prime → ∃ n : ℤ,
      ¬ ((p : ℤ) ∣ (∏ f ∈ ({qPoly, pPoly} : Finset (Polynomial ℤ)), f).eval n) := by
    intro p hp
    have hev : ∀ x : ℤ, (∏ f ∈ ({qPoly, pPoly} : Finset (Polynomial ℤ)), f).eval x
        = (20 * x + 9) * (40 * x + 19) := by
      intro x
      rw [Finset.prod_pair qPoly_ne, Polynomial.eval_mul, qPoly_eval, pPoly_eval]
    by_contra hcon
    have h0 : (p : ℤ) ∣ (∏ f ∈ ({qPoly, pPoly} : Finset (Polynomial ℤ)), f).eval 0 := by
      by_contra hc
      exact hcon ⟨0, hc⟩
    have h1 : (p : ℤ) ∣ (∏ f ∈ ({qPoly, pPoly} : Finset (Polynomial ℤ)), f).eval 1 := by
      by_contra hc
      exact hcon ⟨1, hc⟩
    rw [hev] at h0 h1
    have e : (1 : ℤ) = (20 * 1 + 9) * (40 * 1 + 19) - 10 * ((20 * 0 + 9) * (40 * 0 + 19)) := by
      norm_num
    have h : (p : ℤ) ∣ 1 := by
      rw [e]
      exact dvd_sub h1 (dvd_mul_of_dvd_right h0 10)
    have h' : p ∣ 1 := by exact_mod_cast h
    exact hp.ne_one (Nat.dvd_one.mp h')
  have hinf := hH {qPoly, pPoly} hS hfix
  have hinj : Function.Injective (fun n : ℕ => 40 * n + 19) := by
    intro a b hab
    have h' : 40 * a + 19 = 40 * b + 19 := hab
    omega
  have himg : ((fun n : ℕ => 40 * n + 19) '' {n : ℕ | ∀ f ∈ ({qPoly, pPoly} : Finset (Polynomial ℤ)),
      0 < f.eval (n : ℤ) ∧ Prime (f.eval (n : ℤ))}).Infinite :=
    (Set.infinite_image_iff (fun a _ b _ hab => hinj hab)).mpr hinf
  refine Set.Infinite.mono ?_ himg
  rintro _ ⟨n, hn, rfl⟩
  have hn' : ∀ f ∈ ({qPoly, pPoly} : Finset (Polynomial ℤ)),
      0 < f.eval (n : ℤ) ∧ Prime (f.eval (n : ℤ)) := hn
  have hq := (hn' qPoly (Finset.mem_insert_self _ _)).2
  have hpp := (hn' pPoly (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).2
  rw [qPoly_eval] at hq
  rw [pPoly_eval] at hpp
  have hq' : (20 * n + 9).Prime := by
    rw [Nat.prime_iff_prime_int]
    push_cast
    exact hq
  have hp' : (40 * n + 19).Prime := by
    rw [Nat.prime_iff_prime_int]
    push_cast
    exact hpp
  have hmod : (40 * n + 19) % 40 = 19 := by omega
  have hpq : 40 * n + 19 = 2 * (20 * n + 9) + 1 := by ring
  exact full_reptend_of_safe (p := 40 * n + 19) hp' hq' hpq hmod
