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
/-- `m` is a Carmichael number: composite, greater than one, and every base coprime to `m`
satisfies Fermat's congruence modulo `m`. -/
def IsCarmichael (m : ℕ) : Prop :=
  ¬ m.Prime ∧ 1 < m ∧ ∀ b : ℕ, Nat.Coprime b m → b ^ (m - 1) ≡ 1 [MOD m]

/-- There are infinitely many Carmichael numbers that are products of exactly three distinct
primes. -/
def Result : Prop :=
  Set.Infinite {m : ℕ | IsCarmichael m ∧
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p < q ∧ q < r ∧ m = p * q * r}

-- @@ Proof
def lin (c : ℤ) : Polynomial ℤ := Polynomial.C c * Polynomial.X + Polynomial.C 1

lemma lin_eval (c x : ℤ) : (lin c).eval x = c * x + 1 := by
  simp [lin]

lemma lin_natDegree (c : ℤ) (hc : c ≠ 0) : (lin c).natDegree = 1 := by
  unfold lin
  exact Polynomial.natDegree_linear hc

lemma lin_lc (c : ℤ) (hc : c ≠ 0) : (lin c).leadingCoeff = c := by
  unfold lin
  exact Polynomial.leadingCoeff_linear hc

lemma irr_of_deg_one (f : Polynomial ℤ) (hdeg : f.natDegree = 1) (h0 : f.eval 0 = 1) :
    Irreducible f := by
  have key : ∀ a b : Polynomial ℤ, f = a * b → a.natDegree = 0 → IsUnit a := by
    intro a b hab ha
    have e := congrArg (Polynomial.eval (0 : ℤ)) hab
    rw [Polynomial.eval_mul, h0] at e
    have hu : IsUnit (a.eval 0) :=
      ⟨⟨a.eval 0, b.eval 0, e.symm, by rw [mul_comm]; exact e.symm⟩, rfl⟩
    rw [Polynomial.eq_C_of_natDegree_eq_zero ha, Polynomial.coeff_zero_eq_eval_zero]
    exact Polynomial.isUnit_C.mpr hu
  have hf0 : f ≠ 0 := by
    rintro rfl
    simp at hdeg
  refine ⟨?_, ?_⟩
  · intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro a b hab
    have ha : a ≠ 0 := by
      rintro rfl
      rw [zero_mul] at hab
      exact hf0 hab
    have hb : b ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hab
      exact hf0 hab
    have hd := Polynomial.natDegree_mul ha hb
    rw [← hab, hdeg] at hd
    rcases Nat.eq_zero_or_pos a.natDegree with h | h
    · exact Or.inl (key a b hab h)
    · exact Or.inr (key b a (by rw [hab]; ring) (by omega))

lemma lin_good (c : ℤ) (hc : 0 < c) : Irreducible (lin c) ∧ 0 < (lin c).leadingCoeff := by
  have hc' : c ≠ 0 := ne_of_gt hc
  refine ⟨irr_of_deg_one _ (lin_natDegree c hc') (by rw [lin_eval]; ring), ?_⟩
  rw [lin_lc c hc']
  exact hc

open Classical in
def chernickSet : Finset (Polynomial ℤ) := {lin 6, lin 12, lin 18}

lemma mem_cs {f : Polynomial ℤ} (hf : f ∈ chernickSet) :
    f = lin 6 ∨ f = lin 12 ∨ f = lin 18 := by
  simpa [chernickSet] using hf

lemma cs_good : ∀ f ∈ chernickSet, Irreducible f ∧ 0 < f.leadingCoeff := by
  intro f hf
  rcases mem_cs hf with rfl | rfl | rfl <;> exact lin_good _ (by norm_num)

lemma cs_no_fixed (p : ℕ) (hp : p.Prime) :
    ∃ n : ℤ, ¬ ((p : ℤ) ∣ (∏ f ∈ chernickSet, f).eval n) := by
  refine ⟨0, ?_⟩
  have h1 : (∏ f ∈ chernickSet, f).eval 0 = 1 := by
    rw [Polynomial.eval_prod]
    apply Finset.prod_eq_one
    intro f hf
    rcases mem_cs hf with rfl | rfl | rfl <;> simp [lin_eval]
  rw [h1]
  intro h
  have h' := Int.eq_one_of_dvd_one (by positivity) h
  have hp1 : p = 1 := by exact_mod_cast h'
  exact hp.one_lt.ne' hp1

lemma korselt3 (p q r : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (h1 : p - 1 ∣ p * q * r - 1) (h2 : q - 1 ∣ p * q * r - 1) (h3 : r - 1 ∣ p * q * r - 1)
    (b : ℕ) (hb : Nat.Coprime b (p * q * r)) : b ^ (p * q * r - 1) ≡ 1 [MOD p * q * r] := by
  have fer : ∀ s : ℕ, s.Prime → s ∣ p * q * r → s - 1 ∣ p * q * r - 1 →
      b ^ (p * q * r - 1) ≡ 1 [MOD s] := by
    intro s hs hsd hdiv
    obtain ⟨c, hc⟩ := hdiv
    have hbs : Nat.Coprime b s := Nat.Coprime.coprime_dvd_right hsd hb
    have ht := Nat.ModEq.pow_totient hbs
    rw [Nat.totient_prime hs] at ht
    rw [hc, pow_mul]
    have := ht.pow c
    rwa [one_pow] at this
  have hp' := fer p hp ⟨q * r, by ring⟩ h1
  have hq' := fer q hq ⟨p * r, by ring⟩ h2
  have hr' := fer r hr ⟨p * q, by ring⟩ h3
  have cpq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  have cpr : Nat.Coprime p r := (Nat.coprime_primes hp hr).mpr hpr
  have cqr : Nat.Coprime q r := (Nat.coprime_primes hq hr).mpr hqr
  have hpq' : b ^ (p * q * r - 1) ≡ 1 [MOD p * q] :=
    (Nat.modEq_and_modEq_iff_modEq_mul cpq).mp ⟨hp', hq'⟩
  have cpqr : Nat.Coprime (p * q) r := by
    first
      | exact (Nat.Coprime.mul_right cpr.symm cqr.symm).symm
      | exact Nat.coprime_mul_iff_left.mpr ⟨cpr, cqr⟩
      | exact Nat.Coprime.mul_left cpr cqr
  exact (Nat.modEq_and_modEq_iff_modEq_mul cpqr).mp ⟨hpq', hr'⟩

lemma chernick (k : ℕ) (hp : (6 * k + 1).Prime) (hq : (12 * k + 1).Prime)
    (hr : (18 * k + 1).Prime) :
    IsCarmichael ((6 * k + 1) * (12 * k + 1) * (18 * k + 1)) := by
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h
      norm_num at hp
    · exact h
  have e : (6 * k + 1) * (12 * k + 1) * (18 * k + 1) = 36 * k * (36 * k ^ 2 + 11 * k + 1) + 1 := by
    ring
  have em : (6 * k + 1) * (12 * k + 1) * (18 * k + 1) - 1 = 36 * k * (36 * k ^ 2 + 11 * k + 1) := by
    rw [e, Nat.add_sub_cancel]
  have hP : 36 * k * 1 ≤ 36 * k * (36 * k ^ 2 + 11 * k + 1) :=
    Nat.mul_le_mul (le_refl _) (Nat.le_add_left 1 _)
  refine ⟨?_, ?_, ?_⟩
  · intro hm
    have hd : (6 * k + 1) ∣ (6 * k + 1) * (12 * k + 1) * (18 * k + 1) :=
      ⟨(12 * k + 1) * (18 * k + 1), by ring⟩
    rcases hm.eq_one_or_self_of_dvd _ hd with h | h
    · omega
    · rw [e] at h
      linarith
  · rw [e]
    linarith
  · intro b hb
    have d1 : 6 * k + 1 - 1 ∣ (6 * k + 1) * (12 * k + 1) * (18 * k + 1) - 1 := by
      rw [em, show 6 * k + 1 - 1 = 6 * k by omega]
      exact ⟨6 * (36 * k ^ 2 + 11 * k + 1), by ring⟩
    have d2 : 12 * k + 1 - 1 ∣ (6 * k + 1) * (12 * k + 1) * (18 * k + 1) - 1 := by
      rw [em, show 12 * k + 1 - 1 = 12 * k by omega]
      exact ⟨3 * (36 * k ^ 2 + 11 * k + 1), by ring⟩
    have d3 : 18 * k + 1 - 1 ∣ (6 * k + 1) * (12 * k + 1) * (18 * k + 1) - 1 := by
      rw [em, show 18 * k + 1 - 1 = 18 * k by omega]
      exact ⟨2 * (36 * k ^ 2 + 11 * k + 1), by ring⟩
    exact korselt3 _ _ _ hp hq hr (by omega) (by omega) (by omega) d1 d2 d3 b hb

theorem main : Hypothesis → Result := by
  intro H
  have hA := H chernickSet cs_good cs_no_fixed
  have hmono : StrictMono (fun k : ℕ => (6 * k + 1) * (12 * k + 1) * (18 * k + 1)) := by
    intro a b hab
    show (6 * a + 1) * (12 * a + 1) * (18 * a + 1) < (6 * b + 1) * (12 * b + 1) * (18 * b + 1)
    have h1 : 6 * a + 1 < 6 * b + 1 := by omega
    have h2 : 12 * a + 1 < 12 * b + 1 := by omega
    have h3 : 18 * a + 1 < 18 * b + 1 := by omega
    exact mul_lt_mul'' (mul_lt_mul'' h1 h2 (Nat.zero_le _) (Nat.zero_le _)) h3
      (Nat.zero_le _) (Nat.zero_le _)
  have hinj : ∀ s : Set ℕ,
      Set.InjOn (fun k : ℕ => (6 * k + 1) * (12 * k + 1) * (18 * k + 1)) s := by
    intro s a _ b _ h
    exact hmono.injective h
  have himg := (Set.infinite_image_iff (hinj _)).mpr hA
  refine Set.Infinite.mono ?_ himg
  rintro _ ⟨k, hk, rfl⟩
  have hk' : ∀ f ∈ chernickSet, 0 < f.eval (k : ℤ) ∧ Prime (f.eval (k : ℤ)) := hk
  have h6 := (hk' (lin 6) (by simp [chernickSet])).2
  have h12 := (hk' (lin 12) (by simp [chernickSet])).2
  have h18 := (hk' (lin 18) (by simp [chernickSet])).2
  rw [lin_eval] at h6 h12 h18
  have p6 : (6 * k + 1).Prime := Nat.prime_iff_prime_int.mpr (by push_cast; exact h6)
  have p12 : (12 * k + 1).Prime := Nat.prime_iff_prime_int.mpr (by push_cast; exact h12)
  have p18 : (18 * k + 1).Prime := Nat.prime_iff_prime_int.mpr (by push_cast; exact h18)
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h
      norm_num at p6
    · exact h
  show IsCarmichael _ ∧ _
  exact ⟨chernick k p6 p12 p18, 6 * k + 1, 12 * k + 1, 18 * k + 1, p6, p12, p18,
    by omega, by omega, rfl⟩
