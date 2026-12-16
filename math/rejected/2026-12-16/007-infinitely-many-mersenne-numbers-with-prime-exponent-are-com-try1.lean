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
/-- The linear polynomial `4X + 3`. -/
def P1 : Polynomial ℤ := Polynomial.C 4 * Polynomial.X + Polynomial.C 3

/-- The linear polynomial `8X + 7`. -/
def P2 : Polynomial ℤ := Polynomial.C 8 * Polynomial.X + Polynomial.C 7

/-- There are infinitely many primes `p` such that the Mersenne number `2 ^ p - 1`
is composite. -/
def Result : Prop :=
  {p : ℕ | p.Prime ∧ ¬ Nat.Prime (2 ^ p - 1)}.Infinite

-- @@ Proof
lemma lt_two_pow' (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by norm_num)
    have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
    omega

lemma lin_eval (a b m : ℤ) :
    (Polynomial.C a * Polynomial.X + Polynomial.C b).eval m = a * m + b := by
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]

lemma lin_natDegree (a b : ℤ) (ha : a ≠ 0) :
    (Polynomial.C a * Polynomial.X + Polynomial.C b).natDegree = 1 := by
  first
    | exact Polynomial.natDegree_linear ha
    | rw [Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul_X a ha]

lemma lin_leadingCoeff (a b : ℤ) (ha : a ≠ 0) :
    (Polynomial.C a * Polynomial.X + Polynomial.C b).leadingCoeff = a := by
  first
    | exact Polynomial.leadingCoeff_linear ha
    | (rw [Polynomial.leadingCoeff, lin_natDegree a b ha]
       simp [Polynomial.coeff_C])

lemma lin_ne_zero (a b : ℤ) (ha : a ≠ 0) :
    (Polynomial.C a * Polynomial.X + Polynomial.C b) ≠ 0 := by
  intro h0
  have h1 := lin_natDegree a b ha
  rw [h0, Polynomial.natDegree_zero] at h1
  exact absurd h1 (by norm_num)

lemma lin_irred (a b : ℤ) (ha : a ≠ 0) (hab : IsCoprime a b) :
    Irreducible (Polynomial.C a * Polynomial.X + Polynomial.C b) := by
  have hf0 := lin_ne_zero a b ha
  constructor
  · intro hu
    have hd := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [lin_natDegree a b ha] at hd
    exact one_ne_zero hd
  · intro g h hgh
    have hg0 : g ≠ 0 := by
      rintro rfl; rw [zero_mul] at hgh; exact hf0 hgh
    have hh0 : h ≠ 0 := by
      rintro rfl; rw [mul_zero] at hgh; exact hf0 hgh
    have hdeg : g.natDegree + h.natDegree = 1 := by
      rw [← Polynomial.natDegree_mul hg0 hh0, ← hgh, lin_natDegree a b ha]
    rcases (show g.natDegree = 0 ∨ h.natDegree = 0 by omega) with hg | hh
    · left
      obtain ⟨c, hc⟩ : ∃ c : ℤ, g = Polynomial.C c :=
        ⟨_, Polynomial.eq_C_of_natDegree_eq_zero hg⟩
      rw [hc] at hgh
      have e : ∀ m : ℤ, a * m + b = c * h.eval m := by
        intro m
        rw [← lin_eval a b m, hgh, Polynomial.eval_mul, Polynomial.eval_C]
      have e1 : a = c * (h.eval 1 - h.eval 0) := by
        linear_combination e 1 - e 0
      have e0 : b = c * h.eval 0 := by
        linear_combination e 0
      rw [hc]
      exact Polynomial.isUnit_C.mpr (hab.isUnit_of_dvd' ⟨_, e1⟩ ⟨_, e0⟩)
    · right
      obtain ⟨c, hc⟩ : ∃ c : ℤ, h = Polynomial.C c :=
        ⟨_, Polynomial.eq_C_of_natDegree_eq_zero hh⟩
      rw [hc] at hgh
      have e : ∀ m : ℤ, a * m + b = c * g.eval m := by
        intro m
        rw [← lin_eval a b m, hgh, Polynomial.eval_mul, Polynomial.eval_C, mul_comm]
      have e1 : a = c * (g.eval 1 - g.eval 0) := by
        linear_combination e 1 - e 0
      have e0 : b = c * g.eval 0 := by
        linear_combination e 0
      rw [hc]
      exact Polynomial.isUnit_C.mpr (hab.isUnit_of_dvd' ⟨_, e1⟩ ⟨_, e0⟩)

lemma P1_irred : Irreducible P1 := lin_irred 4 3 (by norm_num) ⟨1, -1, by norm_num⟩

lemma P2_irred : Irreducible P2 := lin_irred 8 7 (by norm_num) ⟨1, -1, by norm_num⟩

lemma P1_lead : (0 : ℤ) < P1.leadingCoeff := by
  have h : P1.leadingCoeff = 4 := lin_leadingCoeff 4 3 (by norm_num)
  rw [h]
  norm_num

lemma P2_lead : (0 : ℤ) < P2.leadingCoeff := by
  have h : P2.leadingCoeff = 8 := lin_leadingCoeff 8 7 (by norm_num)
  rw [h]
  norm_num

lemma P1_eval (m : ℤ) : P1.eval m = 4 * m + 3 := lin_eval 4 3 m

lemma P2_eval (m : ℤ) : P2.eval m = 8 * m + 7 := lin_eval 8 7 m

lemma P_ne : P1 ≠ P2 := by
  intro hEq
  have h : P1.eval 0 = P2.eval 0 := by rw [hEq]
  rw [P1_eval, P2_eval] at h
  norm_num at h

/-- From an infinite set of `n` with `4n+3` and `8n+7` both prime, infinitely many
primes have composite Mersenne number. -/
lemma final_step (T : Set ℕ) (hT : T.Infinite)
    (hmem : ∀ n ∈ T, Nat.Prime (4 * n + 3) ∧ Nat.Prime (8 * n + 7)) :
    {p : ℕ | p.Prime ∧ ¬ Nat.Prime (2 ^ p - 1)}.Infinite := by
  have hT' := hT.diff (Set.finite_singleton (0 : ℕ))
  have hinj : Set.InjOn (fun n : ℕ => 4 * n + 3) (T \ {0}) := by
    intro x _ y _ hxy
    have h : 4 * x + 3 = 4 * y + 3 := hxy
    omega
  refine (hT'.image hinj).mono ?_
  rintro m ⟨n, hn, rfl⟩
  show Nat.Prime (4 * n + 3) ∧ ¬ Nat.Prime (2 ^ (4 * n + 3) - 1)
  obtain ⟨hnT, hn0⟩ := hn
  have hn1 : 1 ≤ n := by
    have hne : n ≠ 0 := by simpa using hn0
    omega
  obtain ⟨hp, hq⟩ := hmem n hnT
  refine ⟨hp, fun hpr => ?_⟩
  haveI : Fact (Nat.Prime (8 * n + 7)) := ⟨hq⟩
  have hq2 : (8 * n + 7) ≠ 2 := by omega
  have hq8 : (8 * n + 7) % 8 = 7 := by omega
  obtain ⟨a, ha⟩ := (ZMod.exists_sq_eq_two_iff hq2).mpr (Or.inr hq8)
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at ha
    have hcast : ((2 : ℕ) : ZMod (8 * n + 7)) = 0 := by exact_mod_cast ha
    have hdvd2 := (CharP.cast_eq_zero_iff (ZMod (8 * n + 7)) (8 * n + 7) 2).mp hcast
    have hle := Nat.le_of_dvd (by norm_num) hdvd2
    omega
  have hpow : (2 : ZMod (8 * n + 7)) ^ (4 * n + 3) = 1 := by
    have hsub : (8 * n + 7) - 1 = 2 * (4 * n + 3) := by omega
    have hstep : (2 : ZMod (8 * n + 7)) ^ (4 * n + 3) = a ^ ((8 * n + 7) - 1) := by
      rw [hsub, pow_mul, pow_two, ha]
    rw [hstep]
    exact ZMod.pow_card_sub_one_eq_one ha0
  have h1le : 1 ≤ 2 ^ (4 * n + 3) := Nat.one_le_pow _ _ (by norm_num)
  have hzero : ((2 ^ (4 * n + 3) - 1 : ℕ) : ZMod (8 * n + 7)) = 0 := by
    have hc : ((2 ^ (4 * n + 3) - 1 : ℕ) : ZMod (8 * n + 7))
        = (2 : ZMod (8 * n + 7)) ^ (4 * n + 3) - 1 := by
      push_cast [Nat.cast_sub h1le] <;> ring
    rw [hc, hpow, sub_self]
  have hdvd : (8 * n + 7) ∣ 2 ^ (4 * n + 3) - 1 :=
    (CharP.cast_eq_zero_iff (ZMod (8 * n + 7)) (8 * n + 7) _).mp hzero
  have hlt : 8 * n + 7 < 2 ^ (4 * n + 3) - 1 := by
    have hA : n < 2 ^ n := lt_two_pow' n
    have hB : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; ring
    have hD : 2 ^ (n + 1) ≤ 2 ^ (4 * n) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have hE : 2 ^ (4 * n + 3) = 8 * 2 ^ (4 * n) := by rw [pow_add]; ring
    omega
  rcases hpr.eq_one_or_self_of_dvd (8 * n + 7) hdvd with h | h
  · omega
  · omega

theorem main : Hypothesis → Result := by
  intro H
  classical
  have hirr : ∀ f ∈ ({P1, P2} : Finset (Polynomial ℤ)),
      Irreducible f ∧ 0 < f.leadingCoeff := by
    intro f hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl
    · exact ⟨P1_irred, P1_lead⟩
    · exact ⟨P2_irred, P2_lead⟩
  have hprod : ∀ m : ℤ,
      (∏ f ∈ ({P1, P2} : Finset (Polynomial ℤ)), f).eval m = (4 * m + 3) * (8 * m + 7) := by
    intro m
    rw [Finset.prod_pair P_ne, Polynomial.eval_mul, P1_eval, P2_eval]
  have hnofix : ∀ p : ℕ, p.Prime →
      ∃ n : ℤ, ¬ ((p : ℤ) ∣ (∏ f ∈ ({P1, P2} : Finset (Polynomial ℤ)), f).eval n) := by
    intro p hp
    by_cases hp2 : p = 2
    · refine ⟨0, ?_⟩
      rw [hprod, hp2]
      norm_num
    · by_cases hp3 : p = 3
      · refine ⟨2, ?_⟩
        rw [hprod, hp3]
        norm_num
      · obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
        have hk2 : p = 2 * k + 1 := by omega
        refine ⟨(k : ℤ), ?_⟩
        rw [hprod]
        intro hdvd
        have hpz : (p : ℤ) = 2 * (k : ℤ) + 1 := by
          rw [hk2]; push_cast; ring
        have h3 : (p : ℤ) ∣ 3 := by
          obtain ⟨c, hc⟩ := hdvd
          refine ⟨c - (16 * (k : ℤ) + 18), ?_⟩
          have hkey : (p : ℤ) * c = (p : ℤ) * (16 * (k : ℤ) + 18) + 3 := by
            rw [← hc, hpz]; ring
          rw [mul_sub, hkey]; ring
        have h3' : p ∣ 3 := by exact_mod_cast h3
        exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3')
  refine final_step {n : ℕ | ∀ f ∈ ({P1, P2} : Finset (Polynomial ℤ)),
      0 < f.eval (n : ℤ) ∧ Prime (f.eval (n : ℤ))} (H {P1, P2} hirr hnofix) ?_
  intro n hn
  have h1 := hn P1 (by simp)
  have h2 := hn P2 (by simp)
  rw [P1_eval] at h1
  rw [P2_eval] at h2
  constructor
  · have hz : Prime (4 * (n : ℤ) + 3) := h1.2
    have hcast : (4 * (n : ℤ) + 3) = ((4 * n + 3 : ℕ) : ℤ) := by push_cast; ring
    rw [hcast] at hz
    exact Nat.prime_iff_prime_int.mpr hz
  · have hz : Prime (8 * (n : ℤ) + 7) := h2.2
    have hcast : (8 * (n : ℤ) + 7) = ((8 * n + 7 : ℕ) : ℤ) := by push_cast; ring
    rw [hcast] at hz
    exact Nat.prime_iff_prime_int.mpr hz
