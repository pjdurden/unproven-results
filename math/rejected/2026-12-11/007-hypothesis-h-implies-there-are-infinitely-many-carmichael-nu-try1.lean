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
/-- A Carmichael number: a composite `n > 1` with `a^(n-1) ≡ 1 (mod n)` for all `a` coprime to `n`. -/
def IsCarmichael (n : ℕ) : Prop :=
  1 < n ∧ ¬ n.Prime ∧ ∀ a : ℕ, Nat.Coprime a n → a ^ (n - 1) ≡ 1 [MOD n]

/-- There are infinitely many Carmichael numbers that are a product of three distinct primes. -/
def Result : Prop :=
  Set.Infinite {n : ℕ | IsCarmichael n ∧
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p < q ∧ q < r ∧ n = p * q * r}

-- @@ Proof
open Polynomial

def lin (a : ℤ) : Polynomial ℤ := C a * X + C 1

lemma lin_irr (a : ℤ) (ha : a ≠ 0) : Irreducible (lin a) := by
  have hdeg : (lin a).natDegree = 1 := natDegree_linear ha
  have he : (lin a).eval 0 = 1 := by simp [lin]
  rw [irreducible_iff]
  refine ⟨fun hu => ?_, fun f g hfg => ?_⟩
  · have := natDegree_eq_zero_of_isUnit hu
    omega
  · have hf0 : f ≠ 0 := by
      rintro rfl
      rw [hfg, zero_mul, natDegree_zero] at hdeg
      exact absurd hdeg (by norm_num)
    have hg0 : g ≠ 0 := by
      rintro rfl
      rw [hfg, mul_zero, natDegree_zero] at hdeg
      exact absurd hdeg (by norm_num)
    have hd := natDegree_mul hf0 hg0
    rw [← hfg, hdeg] at hd
    rw [hfg, eval_mul] at he
    have key : ∀ u v : Polynomial ℤ, u.natDegree = 0 → u.eval 0 * v.eval 0 = 1 → IsUnit u := by
      intro u v hu huv
      rw [eq_C_of_natDegree_eq_zero hu]
      refine IsUnit.map C ?_
      rw [coeff_zero_eq_eval_zero]
      exact isUnit_iff_exists_inv.mpr ⟨_, huv⟩
    rcases Nat.eq_zero_or_pos f.natDegree with h0 | h0
    · exact Or.inl (key f g h0 he)
    · exact Or.inr (key g f (by omega) (by rw [mul_comm]; exact he))

lemma lin_lc (a : ℤ) (ha : 0 < a) : 0 < (lin a).leadingCoeff := by
  unfold lin
  rw [leadingCoeff_linear ha.ne']
  exact ha

lemma fermat_step {a p m : ℕ} (hp : p.Prime) (ha : Nat.Coprime a p) (hd : (p - 1) ∣ m) :
    a ^ m ≡ 1 [MOD p] := by
  obtain ⟨t, rfl⟩ := hd
  have h1 : a ^ (p - 1) ≡ 1 [MOD p] := by
    have := Nat.ModEq.pow_totient ha
    rwa [Nat.totient_prime hp] at this
  have := h1.pow t
  rwa [one_pow, ← pow_mul] at this

lemma korselt3 {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (dp : (p - 1) ∣ p * q * r - 1) (dq : (q - 1) ∣ p * q * r - 1)
    (dr : (r - 1) ∣ p * q * r - 1) :
    IsCarmichael (p * q * r) := by
  refine ⟨?_, ?_, ?_⟩
  · have := Nat.mul_le_mul (Nat.mul_le_mul hp.two_le hq.two_le) hr.two_le
    exact lt_of_lt_of_le (by norm_num) this
  · intro h
    rcases Nat.prime_mul_iff.mp h with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact hr.one_lt.ne' h2
    · have := Nat.mul_le_mul hp.two_le hq.two_le
      rw [h2] at this
      norm_num at this
  · intro a ha
    have cp : Nat.Coprime a p := Nat.Coprime.coprime_dvd_right ⟨q * r, by ring⟩ ha
    have cq : Nat.Coprime a q := Nat.Coprime.coprime_dvd_right ⟨p * r, by ring⟩ ha
    have cr : Nat.Coprime a r := Nat.Coprime.coprime_dvd_right ⟨p * q, by ring⟩ ha
    have hpq' : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
    have hpr' : Nat.Coprime p r := (Nat.coprime_primes hp hr).mpr hpr
    have hqr' : Nat.Coprime q r := (Nat.coprime_primes hq hr).mpr hqr
    have h12 := (Nat.modEq_and_modEq_iff_modEq_mul hpq').mp
      ⟨fermat_step hp cp dp, fermat_step hq cq dq⟩
    exact (Nat.modEq_and_modEq_iff_modEq_mul (Nat.coprime_mul_iff_left.mpr ⟨hpr', hqr'⟩)).mp
      ⟨h12, fermat_step hr cr dr⟩

def chernick (k : ℕ) : ℕ := (6 * k + 1) * (12 * k + 1) * (18 * k + 1)

lemma chernick_sub (k : ℕ) :
    (6 * k + 1) * (12 * k + 1) * (18 * k + 1) - 1 = 36 * k * (36 * k ^ 2 + 11 * k + 1) := by
  have : (6 * k + 1) * (12 * k + 1) * (18 * k + 1) = 36 * k * (36 * k ^ 2 + 11 * k + 1) + 1 := by
    ring
  rw [this]
  omega

lemma chernick_mem {k : ℕ} (h1 : (6 * k + 1).Prime) (h2 : (12 * k + 1).Prime)
    (h3 : (18 * k + 1).Prime) :
    chernick k ∈ {n : ℕ | IsCarmichael n ∧
      ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p < q ∧ q < r ∧ n = p * q * r} := by
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · exact absurd h1 (by norm_num)
    · exact h
  have hs := chernick_sub k
  have e6 : 6 * k + 1 - 1 = 6 * k := by omega
  have e12 : 12 * k + 1 - 1 = 12 * k := by omega
  have e18 : 18 * k + 1 - 1 = 18 * k := by omega
  show IsCarmichael (chernick k) ∧
      ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p < q ∧ q < r ∧ chernick k = p * q * r
  refine ⟨?_, 6 * k + 1, 12 * k + 1, 18 * k + 1, h1, h2, h3, by omega, by omega, rfl⟩
  unfold chernick
  apply korselt3 h1 h2 h3 (by omega) (by omega) (by omega)
  · rw [hs, e6]; exact ⟨6 * (36 * k ^ 2 + 11 * k + 1), by ring⟩
  · rw [hs, e12]; exact ⟨3 * (36 * k ^ 2 + 11 * k + 1), by ring⟩
  · rw [hs, e18]; exact ⟨2 * (36 * k ^ 2 + 11 * k + 1), by ring⟩

lemma chernick_inj : Function.Injective chernick := by
  apply StrictMono.injective
  intro a b hab
  unfold chernick
  have h1 : 6 * a + 1 < 6 * b + 1 := by omega
  have h2 : 12 * a + 1 < 12 * b + 1 := by omega
  have h3 : 18 * a + 1 < 18 * b + 1 := by omega
  exact mul_lt_mul'' (mul_lt_mul'' h1 h2 (Nat.zero_le _) (Nat.zero_le _)) h3
    (Nat.zero_le _) (Nat.zero_le _)

theorem main : Hypothesis → Result := by
  intro h
  unfold Hypothesis at h
  unfold Result
  classical
  have hirr : ∀ f ∈ ({lin 6, lin 12, lin 18} : Finset (Polynomial ℤ)),
      Irreducible f ∧ 0 < f.leadingCoeff := by
    intro f hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl <;>
      exact ⟨lin_irr _ (by norm_num), lin_lc _ (by norm_num)⟩
  have hev : ∀ f ∈ ({lin 6, lin 12, lin 18} : Finset (Polynomial ℤ)), f.eval 0 = 1 := by
    intro f hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl <;> simp [lin]
  have hfix : ∀ p : ℕ, p.Prime → ∃ n : ℤ,
      ¬ ((p : ℤ) ∣ (∏ f ∈ ({lin 6, lin 12, lin 18} : Finset (Polynomial ℤ)), f).eval n) := by
    intro p hp
    refine ⟨0, ?_⟩
    simp only [Polynomial.eval_prod]
    rw [Finset.prod_eq_one hev]
    intro hd
    have := Int.eq_one_of_dvd_one (by positivity) hd
    exact hp.one_lt.ne' (by exact_mod_cast this)
  have H := h _ hirr hfix
  have hsub : chernick '' {n : ℕ | ∀ f ∈ ({lin 6, lin 12, lin 18} : Finset (Polynomial ℤ)),
      0 < f.eval (n : ℤ) ∧ Prime (f.eval (n : ℤ))} ⊆
      {n : ℕ | IsCarmichael n ∧
        ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p < q ∧ q < r ∧ n = p * q * r} := by
    rintro _ ⟨k, hk, rfl⟩
    have hk' : ∀ f ∈ ({lin 6, lin 12, lin 18} : Finset (Polynomial ℤ)),
        0 < f.eval (k : ℤ) ∧ Prime (f.eval (k : ℤ)) := hk
    have h6 := (hk' (lin 6) (by simp)).2
    have h12 := (hk' (lin 12) (by simp)).2
    have h18 := (hk' (lin 18) (by simp)).2
    simp only [lin, eval_add, eval_mul, eval_C, eval_X] at h6 h12 h18
    have p6 : (6 * k + 1).Prime := by
      rw [Nat.prime_iff_prime_int]; push_cast; exact h6
    have p12 : (12 * k + 1).Prime := by
      rw [Nat.prime_iff_prime_int]; push_cast; exact h12
    have p18 : (18 * k + 1).Prime := by
      rw [Nat.prime_iff_prime_int]; push_cast; exact h18
    exact chernick_mem p6 p12 p18
  exact Set.Infinite.mono hsub (Set.Infinite.image (fun a _ b _ hab => chernick_inj hab) H)
