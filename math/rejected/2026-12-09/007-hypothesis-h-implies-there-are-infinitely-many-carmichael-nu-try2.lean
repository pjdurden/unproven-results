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
/-- `n` is a product of three primes `p < q < r` and satisfies Fermat's congruence
`b ^ n ≡ b (mod n)` for every base `b`: a Carmichael number with exactly three prime factors. -/
def IsCarmichaelThree (n : ℕ) : Prop :=
  ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p < q ∧ q < r ∧ n = p * q * r ∧
    ∀ b : ℕ, b ^ n ≡ b [MOD n]

/-- There are infinitely many Carmichael numbers with exactly three prime factors. -/
def Result : Prop := Set.Infinite {n : ℕ | IsCarmichaelThree n}

-- @@ Proof
theorem lin_irred (a : ℤ) (ha : a ≠ 0) :
    Irreducible (Polynomial.C a * Polynomial.X + Polynomial.C 1 : Polynomial ℤ) := by
  have hdeg : (Polynomial.C a * Polynomial.X + Polynomial.C 1 : Polynomial ℤ).natDegree = 1 := by
    first
    | exact Polynomial.natDegree_linear ha
    | exact Polynomial.natDegree_eq_of_degree_eq_some (Polynomial.degree_linear ha)
  have hc0 : (Polynomial.C a * Polynomial.X + Polynomial.C 1 : Polynomial ℤ).coeff 0 = 1 := by
    simp
  refine ⟨fun hu => ?_, ?_⟩
  · have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro g h hf
    have hg0 : g ≠ 0 := by
      rintro rfl
      rw [hf, zero_mul, Polynomial.coeff_zero] at hc0
      exact zero_ne_one hc0
    have hh0 : h ≠ 0 := by
      rintro rfl
      rw [hf, mul_zero, Polynomial.coeff_zero] at hc0
      exact zero_ne_one hc0
    have hsum := Polynomial.natDegree_mul hg0 hh0
    rw [← hf, hdeg] at hsum
    have hprod : g.coeff 0 * h.coeff 0 = 1 := by
      rw [← Polynomial.mul_coeff_zero, ← hf, hc0]
    have hprod' : h.coeff 0 * g.coeff 0 = 1 := by
      rw [mul_comm]; exact hprod
    have ug : IsUnit (g.coeff 0) := ⟨⟨g.coeff 0, h.coeff 0, hprod, hprod'⟩, rfl⟩
    have uh : IsUnit (h.coeff 0) := ⟨⟨h.coeff 0, g.coeff 0, hprod', hprod⟩, rfl⟩
    rcases (by omega : g.natDegree = 0 ∨ h.natDegree = 0) with hg | hh
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero hg]
      exact Polynomial.isUnit_C.mpr ug
    · right
      rw [Polynomial.eq_C_of_natDegree_eq_zero hh]
      exact Polynomial.isUnit_C.mpr uh

theorem lin_lc (a : ℤ) (ha : 0 < a) :
    0 < (Polynomial.C a * Polynomial.X + Polynomial.C 1 : Polynomial ℤ).leadingCoeff := by
  rw [Polynomial.leadingCoeff_linear ha.ne']
  exact ha

theorem pow_modEq_self_of_dvd {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) (hdiv : p - 1 ∣ m - 1)
    (b : ℕ) : b ^ m ≡ b [MOD p] := by
  rcases Nat.coprime_or_dvd_of_prime hp b with hc | hd
  · obtain ⟨t, ht⟩ := hdiv
    have hm' : m = (p - 1) * t + 1 := by rw [← ht]; omega
    have hf : b ^ (p - 1) ≡ 1 [MOD p] := by
      have := Nat.ModEq.pow_totient hc.symm
      rwa [Nat.totient_prime hp] at this
    calc b ^ m = (b ^ (p - 1)) ^ t * b := by rw [hm', pow_succ, pow_mul]
      _ ≡ 1 ^ t * b [MOD p] := (hf.pow t).mul_right b
      _ = b := by rw [one_pow, one_mul]
  · have h0 : b ≡ 0 [MOD p] := (Nat.modEq_zero_iff_dvd).mpr hd
    have h1 : b ^ m ≡ 0 [MOD p] := (Nat.modEq_zero_iff_dvd).mpr (dvd_pow hd (by omega))
    exact h1.trans h0.symm

theorem three_crt {p q r x y : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (h1 : x ≡ y [MOD p]) (h2 : x ≡ y [MOD q]) (h3 : x ≡ y [MOD r]) :
    x ≡ y [MOD p * q * r] := by
  have hpq' : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  have hpr' : Nat.Coprime p r := (Nat.coprime_primes hp hr).mpr hpr
  have hqr' : Nat.Coprime q r := (Nat.coprime_primes hq hr).mpr hqr
  have h12 : x ≡ y [MOD p * q] := (Nat.modEq_and_modEq_iff_modEq_mul hpq').mp ⟨h1, h2⟩
  have hc : Nat.Coprime (p * q) r := Nat.coprime_mul_iff_left.mpr ⟨hpr', hqr'⟩
  exact (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨h12, h3⟩

theorem chernick_good (k : ℕ) (hp : (6 * k + 1).Prime) (hq : (12 * k + 1).Prime)
    (hr : (18 * k + 1).Prime) :
    IsCarmichaelThree ((6 * k + 1) * (12 * k + 1) * (18 * k + 1)) := by
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h
      exact absurd hp (by norm_num)
    · exact h
  have hN : (6 * k + 1) * (12 * k + 1) * (18 * k + 1)
      = 36 * k * (36 * k ^ 2 + 11 * k + 1) + 1 := by ring
  have hpos : 1 ≤ (6 * k + 1) * (12 * k + 1) * (18 * k + 1) := by
    rw [hN]; exact Nat.le_add_left 1 _
  have dp : 6 * k + 1 - 1 ∣ (6 * k + 1) * (12 * k + 1) * (18 * k + 1) - 1 :=
    ⟨6 * (36 * k ^ 2 + 11 * k + 1), by
      rw [hN, Nat.add_sub_cancel, Nat.add_sub_cancel]; ring⟩
  have dq : 12 * k + 1 - 1 ∣ (6 * k + 1) * (12 * k + 1) * (18 * k + 1) - 1 :=
    ⟨3 * (36 * k ^ 2 + 11 * k + 1), by
      rw [hN, Nat.add_sub_cancel, Nat.add_sub_cancel]; ring⟩
  have dr : 18 * k + 1 - 1 ∣ (6 * k + 1) * (12 * k + 1) * (18 * k + 1) - 1 :=
    ⟨2 * (36 * k ^ 2 + 11 * k + 1), by
      rw [hN, Nat.add_sub_cancel, Nat.add_sub_cancel]; ring⟩
  refine ⟨6 * k + 1, 12 * k + 1, 18 * k + 1, hp, hq, hr, by omega, by omega, rfl, fun b => ?_⟩
  exact three_crt hp hq hr (by omega) (by omega) (by omega)
    (pow_modEq_self_of_dvd hp hpos dp b) (pow_modEq_self_of_dvd hq hpos dq b)
    (pow_modEq_self_of_dvd hr hpos dr b)

theorem chernick_strictMono :
    StrictMono (fun k : ℕ => (6 * k + 1) * (12 * k + 1) * (18 * k + 1)) := by
  intro a b hab
  have h1 : 6 * a + 1 < 6 * b + 1 := by omega
  have h2 : 12 * a + 1 < 12 * b + 1 := by omega
  have h3 : 18 * a + 1 < 18 * b + 1 := by omega
  show (6 * a + 1) * (12 * a + 1) * (18 * a + 1) < (6 * b + 1) * (12 * b + 1) * (18 * b + 1)
  exact mul_lt_mul'' (mul_lt_mul'' h1 h2 (Nat.zero_le _) (Nat.zero_le _)) h3
    (Nat.zero_le _) (Nat.zero_le _)

theorem main : Hypothesis → Result := by
  intro H
  classical
  obtain ⟨S, hS⟩ : ∃ S : Finset (Polynomial ℤ),
      S = {Polynomial.C 6 * Polynomial.X + Polynomial.C 1,
           Polynomial.C 12 * Polynomial.X + Polynomial.C 1,
           Polynomial.C 18 * Polynomial.X + Polynomial.C 1} := ⟨_, rfl⟩
  have hmem : ∀ f ∈ S, f = Polynomial.C 6 * Polynomial.X + Polynomial.C 1 ∨
      f = Polynomial.C 12 * Polynomial.X + Polynomial.C 1 ∨
      f = Polynomial.C 18 * Polynomial.X + Polynomial.C 1 := by
    intro f hf
    rw [hS] at hf
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hf
  have h1 : (Polynomial.C 6 * Polynomial.X + Polynomial.C 1 : Polynomial ℤ) ∈ S := by
    rw [hS]; exact Finset.mem_insert_self _ _
  have h2 : (Polynomial.C 12 * Polynomial.X + Polynomial.C 1 : Polynomial ℤ) ∈ S := by
    rw [hS]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have h3 : (Polynomial.C 18 * Polynomial.X + Polynomial.C 1 : Polynomial ℤ) ∈ S := by
    rw [hS]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hirr : ∀ f ∈ S, Irreducible f ∧ 0 < f.leadingCoeff := by
    intro f hf
    rcases hmem f hf with rfl | rfl | rfl
    · exact ⟨lin_irred 6 (by norm_num), lin_lc 6 (by norm_num)⟩
    · exact ⟨lin_irred 12 (by norm_num), lin_lc 12 (by norm_num)⟩
    · exact ⟨lin_irred 18 (by norm_num), lin_lc 18 (by norm_num)⟩
  have heval0 : ∀ f ∈ S, f.eval 0 = 1 := by
    intro f hf
    rcases hmem f hf with rfl | rfl | rfl <;> simp
  have hfix : ∀ p : ℕ, p.Prime → ∃ n : ℤ, ¬ ((p : ℤ) ∣ (∏ f ∈ S, f).eval n) := by
    intro p hp
    refine ⟨0, ?_⟩
    have h0 : (∏ f ∈ S, f).eval 0 = 1 := by
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_one heval0
    rw [h0]
    intro hd
    exact hp.not_dvd_one (by exact_mod_cast hd)
  have hT := H S hirr hfix
  have hinj : Set.InjOn (fun k : ℕ => (6 * k + 1) * (12 * k + 1) * (18 * k + 1))
      {n : ℕ | ∀ f ∈ S, 0 < f.eval (n : ℤ) ∧ Prime (f.eval (n : ℤ))} :=
    fun _ _ _ _ hab => chernick_strictMono.injective hab
  have himg : ((fun k : ℕ => (6 * k + 1) * (12 * k + 1) * (18 * k + 1)) ''
      {n : ℕ | ∀ f ∈ S, 0 < f.eval (n : ℤ) ∧ Prime (f.eval (n : ℤ))}).Infinite :=
    (Set.infinite_image_iff hinj).mpr hT
  have hsub : (fun k : ℕ => (6 * k + 1) * (12 * k + 1) * (18 * k + 1)) ''
      {n : ℕ | ∀ f ∈ S, 0 < f.eval (n : ℤ) ∧ Prime (f.eval (n : ℤ))}
      ⊆ {n : ℕ | IsCarmichaelThree n} := by
    rintro _ ⟨k, hk, rfl⟩
    have hk' : ∀ f ∈ S, 0 < f.eval (k : ℤ) ∧ Prime (f.eval (k : ℤ)) := hk
    have e1 := (hk' _ h1).2
    have e2 := (hk' _ h2).2
    have e3 := (hk' _ h3).2
    have hp : (6 * k + 1).Prime := by
      rw [Nat.prime_iff_prime_int]; push_cast; simpa using e1
    have hq : (12 * k + 1).Prime := by
      rw [Nat.prime_iff_prime_int]; push_cast; simpa using e2
    have hr : (18 * k + 1).Prime := by
      rw [Nat.prime_iff_prime_int]; push_cast; simpa using e3
    show IsCarmichaelThree ((6 * k + 1) * (12 * k + 1) * (18 * k + 1))
    exact chernick_good k hp hq hr
  exact Set.Infinite.mono hsub himg
