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
/-- `N` is a Carmichael number: composite, and `a ^ N ≡ a (mod N)` for every natural `a`. -/
def IsCarmichael (N : ℕ) : Prop :=
  1 < N ∧ ¬ N.Prime ∧ ∀ a : ℕ, a ^ N ≡ a [MOD N]

/-- For every `k ≥ 3` there are infinitely many Carmichael numbers that are a product of
exactly `k` distinct primes. -/
def Result : Prop :=
  ∀ k : ℕ, 3 ≤ k →
    Set.Infinite {N : ℕ | IsCarmichael N ∧
      ∃ ps : Finset ℕ, ps.card = k ∧ (∀ p ∈ ps, p.Prime) ∧ N = ∏ p ∈ ps, p}

-- @@ Proof
/-- multipliers 1, 2, 3, 6, 12, 24, ... -/
def mult : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | (j + 2) => 3 * 2 ^ j

lemma mult_strictMono : StrictMono mult := by
  apply strictMono_nat_of_lt_succ
  intro i
  match i with
  | 0 => decide
  | 1 => decide
  | j + 2 =>
    show 3 * 2 ^ j < 3 * 2 ^ (j + 1)
    have : 0 < 2 ^ j := by positivity
    rw [pow_succ]
    first | omega | linarith | nlinarith

lemma mult_pos (i : ℕ) : 0 < mult i :=
  lt_of_lt_of_le (by decide : 0 < mult 0) (mult_strictMono.monotone (Nat.zero_le i))

lemma sum_mult (m : ℕ) : ∑ i ∈ Finset.range (m + 2), mult i = 3 * 2 ^ m := by
  induction m with
  | zero => first | rfl | decide | simp [Finset.sum_range_succ, mult]
  | succ m ih =>
    rw [show m + 1 + 2 = (m + 2) + 1 by ring, Finset.sum_range_succ, ih]
    have h : mult (m + 2) = 3 * 2 ^ m := by first | rfl | simp [mult]
    rw [h, pow_succ]
    ring

lemma mult_dvd (m : ℕ) (hm : 1 ≤ m) : ∀ i, i < m + 2 → mult i ∣ 3 * 2 ^ m
  | 0, _ => one_dvd _
  | 1, _ => Dvd.dvd.mul_left (dvd_pow_self 2 (by omega)) 3
  | j + 2, hj => mul_dvd_mul_left 3 (pow_dvd_pow 2 (by omega))

lemma prod_one_add (M : ℕ) (c : ℕ → ℕ) (K : ℕ) :
    ∃ B, ∏ i ∈ Finset.range K, (M * c i + 1)
      = 1 + M * (∑ i ∈ Finset.range K, c i) + M ^ 2 * B := by
  induction K with
  | zero => exact ⟨0, by simp⟩
  | succ K ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨B + (∑ i ∈ Finset.range K, c i) * c K + B * M * c K, ?_⟩
    rw [Finset.prod_range_succ, Finset.sum_range_succ, hB]
    ring

lemma pow_modEq_self {p N : ℕ} (hp : p.Prime) (hN : 1 ≤ N) (hd : p - 1 ∣ N - 1) (a : ℕ) :
    a ^ N ≡ a [MOD p] := by
  haveI := Fact.mk hp
  first
  | rw [← ZMod.eq_iff_modEq_nat]
  | rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  obtain ⟨t, ht⟩ := hd
  have hN' : N = (p - 1) * t + 1 := by rw [← ht]; omega
  rw [hN']
  by_cases ha : (a : ZMod p) = 0
  · rw [ha]
    first | simp | exact zero_pow (Nat.succ_ne_zero _)
  · rw [pow_succ, pow_mul, ZMod.pow_card_sub_one_eq_one ha, one_pow, one_mul]

lemma korselt_aux (q : ℕ → ℕ) (K N : ℕ) (hq : ∀ i < K, (q i).Prime)
    (hinj : ∀ i < K, ∀ j < K, q i = q j → i = j) (hN : 1 ≤ N)
    (hd : ∀ i < K, q i - 1 ∣ N - 1) (a : ℕ) :
    ∀ j ≤ K, a ^ N ≡ a [MOD ∏ i ∈ Finset.range j, q i] := by
  intro j
  induction j with
  | zero => intro _; simp [Nat.modEq_one]
  | succ j ih =>
    intro hj
    have hjK : j < K := by omega
    rw [Finset.prod_range_succ]
    have hcop : Nat.Coprime (∏ i ∈ Finset.range j, q i) (q j) := by
      apply Nat.Coprime.prod_left
      intro i hi
      rw [Finset.mem_range] at hi
      apply (Nat.coprime_primes (hq i (by omega)) (hq j hjK)).mpr
      intro h
      have := hinj i (by omega) j hjK h
      omega
    exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
      ⟨ih (by omega), pow_modEq_self (hq j hjK) hN (hd j hjK) a⟩

lemma carmichael_of_primes (s K n : ℕ) (hK : 2 ≤ K) (hs : 0 < s) (hn : 0 < n)
    (hsum : ∑ i ∈ Finset.range K, mult i = s) (hdvd : ∀ i < K, mult i ∣ s)
    (hprime : ∀ i < K, (s * n * mult i + 1).Prime) :
    IsCarmichael (∏ i ∈ Finset.range K, (s * n * mult i + 1)) ∧
    ∃ ps : Finset ℕ, ps.card = K ∧ (∀ p ∈ ps, p.Prime) ∧
      ∏ i ∈ Finset.range K, (s * n * mult i + 1) = ∏ p ∈ ps, p := by
  have hinj : Function.Injective (fun i => s * n * mult i + 1) := by
    intro i j h
    have h' : s * n * mult i + 1 = s * n * mult j + 1 := h
    exact mult_strictMono.injective
      (Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hs hn) (Nat.add_right_cancel h'))
  obtain ⟨B, hB⟩ := prod_one_add (s * n) mult K
  rw [hsum] at hB
  have e : ∏ i ∈ Finset.range K, (s * n * mult i + 1) = s * n * (s + s * n * B) + 1 := by
    rw [hB]; ring
  have hdv : ∀ i < K, s * n * mult i + 1 ∣ ∏ j ∈ Finset.range K, (s * n * mult j + 1) :=
    fun i hi => Finset.dvd_prod_of_mem (fun j => s * n * mult j + 1) (Finset.mem_range.mpr hi)
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [e]
    have : 0 < s * n * (s + s * n * B) :=
      Nat.mul_pos (Nat.mul_pos hs hn) (lt_of_lt_of_le hs (Nat.le_add_right _ _))
    omega
  · intro hNp
    have h0 := (Nat.prime_dvd_prime_iff_eq (hprime 0 (by omega)) hNp).mp (hdv 0 (by omega))
    have h1 := (Nat.prime_dvd_prime_iff_eq (hprime 1 (by omega)) hNp).mp (hdv 1 (by omega))
    have h01 : (0 : ℕ) = 1 := hinj (h0.trans h1.symm)
    exact absurd h01 (by norm_num)
  · intro a
    refine korselt_aux (fun i => s * n * mult i + 1) K _ hprime
      (fun i _ j _ h => hinj h) ?_ ?_ a K le_rfl
    · rw [e]; omega
    · intro i hi
      show s * n * mult i + 1 - 1 ∣ ∏ j ∈ Finset.range K, (s * n * mult j + 1) - 1
      rw [e]
      simp only [Nat.add_sub_cancel]
      exact mul_dvd_mul_left (s * n)
        (dvd_add (hdvd i hi) (((hdvd i hi).mul_right n).mul_right B))
  · refine ⟨(Finset.range K).image (fun i => s * n * mult i + 1), ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
    · intro p hp
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
      exact hprime i (Finset.mem_range.mp hi)
    · symm
      apply Finset.prod_image
      intro x _ y _ h
      exact hinj h

lemma irr_of_natDegree_one {f : Polynomial ℤ} (h1 : f.natDegree = 1) (h0 : f.coeff 0 = 1) :
    Irreducible f := by
  rw [irreducible_iff]
  refine ⟨fun hu => ?_, fun a b hab => ?_⟩
  · have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · have ha : a ≠ 0 := by
      rintro rfl
      rw [zero_mul] at hab
      rw [hab, Polynomial.natDegree_zero] at h1
      exact absurd h1 (by norm_num)
    have hb : b ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hab
      rw [hab, Polynomial.natDegree_zero] at h1
      exact absurd h1 (by norm_num)
    have hdeg : a.natDegree + b.natDegree = 1 := by
      rw [← Polynomial.natDegree_mul ha hb, ← hab, h1]
    have hc : a.coeff 0 * b.coeff 0 = 1 := by
      rw [← Polynomial.mul_coeff_zero, ← hab, h0]
    have hc' : b.coeff 0 * a.coeff 0 = 1 := by rw [mul_comm]; exact hc
    have hua : IsUnit (a.coeff 0) := isUnit_iff_exists_inv.mpr ⟨b.coeff 0, hc⟩
    have hub : IsUnit (b.coeff 0) := isUnit_iff_exists_inv.mpr ⟨a.coeff 0, hc'⟩
    by_cases hda : a.natDegree = 0
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero hda]
      exact Polynomial.isUnit_C.mpr hua
    · right
      have hdb : b.natDegree = 0 := by omega
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdb]
      exact Polynomial.isUnit_C.mpr hub

def cpoly (s i : ℕ) : Polynomial ℤ :=
  Polynomial.C ((s * mult i : ℕ) : ℤ) * Polynomial.X + Polynomial.C 1

lemma cpoly_eval (s i : ℕ) (x : ℤ) :
    (cpoly s i).eval x = ((s * mult i : ℕ) : ℤ) * x + 1 := by
  simp [cpoly]

lemma cpoly_coeff_zero (s i : ℕ) : (cpoly s i).coeff 0 = 1 := by
  simp [cpoly]

lemma cpoly_natDegree (s i : ℕ) (hc : 0 < s * mult i) : (cpoly s i).natDegree = 1 := by
  have hc' : ((s * mult i : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hc.ne'
  unfold cpoly
  first
  | exact Polynomial.natDegree_linear hc'
  | rw [Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul_X _ hc']
  | compute_degree!

lemma cpoly_leadingCoeff (s i : ℕ) (hc : 0 < s * mult i) :
    (cpoly s i).leadingCoeff = ((s * mult i : ℕ) : ℤ) := by
  have hc' : ((s * mult i : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hc.ne'
  first
  | (unfold cpoly; exact Polynomial.leadingCoeff_linear hc')
  | (rw [Polynomial.leadingCoeff, cpoly_natDegree s i hc]; simp [cpoly])

lemma cpoly_good (s i : ℕ) (hs : 0 < s) :
    Irreducible (cpoly s i) ∧ 0 < (cpoly s i).leadingCoeff := by
  have hc : 0 < s * mult i := Nat.mul_pos hs (mult_pos i)
  refine ⟨irr_of_natDegree_one (cpoly_natDegree s i hc) (cpoly_coeff_zero s i), ?_⟩
  rw [cpoly_leadingCoeff s i hc]
  exact_mod_cast hc

theorem main : Hypothesis → Result := by
  intro H
  unfold Hypothesis at H
  unfold Result
  intro k hk
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have hm : 1 ≤ m := by omega
  have hs : 0 < 3 * 2 ^ m := by positivity
  have hirr : ∀ g ∈ (Finset.range (m + 2)).image (cpoly (3 * 2 ^ m)),
      Irreducible g ∧ 0 < g.leadingCoeff := by
    intro g hg
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hg
    exact cpoly_good _ i hs
  have hfix : ∀ p : ℕ, p.Prime → ∃ x : ℤ,
      ¬ ((p : ℤ) ∣ (∏ g ∈ (Finset.range (m + 2)).image (cpoly (3 * 2 ^ m)), g).eval x) := by
    intro p hp
    refine ⟨0, ?_⟩
    rw [Polynomial.eval_prod, Finset.prod_eq_one]
    · exact Prime.not_dvd_one (Nat.prime_iff_prime_int.mp hp)
    · intro g hg
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hg
      simp [cpoly]
  have hT := H _ hirr hfix
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B, hB⟩
  obtain ⟨n, hn, hnB⟩ := hT.exists_gt B
  rw [Set.mem_setOf_eq] at hn
  have hprime : ∀ i < m + 2, (3 * 2 ^ m * n * mult i + 1).Prime := by
    intro i hi
    have h := (hn (cpoly (3 * 2 ^ m) i)
      (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi))).2
    rw [cpoly_eval] at h
    apply Nat.prime_iff_prime_int.mpr
    have e : ((3 * 2 ^ m * n * mult i + 1 : ℕ) : ℤ)
        = ((3 * 2 ^ m * mult i : ℕ) : ℤ) * (n : ℤ) + 1 := by
      push_cast; ring
    rw [e]; exact h
  have hn0 : 0 < n := by omega
  obtain ⟨hC, hps⟩ := carmichael_of_primes (3 * 2 ^ m) (m + 2) n (by omega) hs hn0
    (sum_mult m) (fun i hi => mult_dvd m hm i hi) hprime
  have hle := (mem_upperBounds.mp hB) (∏ i ∈ Finset.range (m + 2), (3 * 2 ^ m * n * mult i + 1))
    (by rw [Set.mem_setOf_eq]; exact ⟨hC, hps⟩)
  have hq0 : 3 * 2 ^ m * n * mult 0 + 1 ∣
      ∏ i ∈ Finset.range (m + 2), (3 * 2 ^ m * n * mult i + 1) :=
    Finset.dvd_prod_of_mem (fun i => 3 * 2 ^ m * n * mult i + 1)
      (Finset.mem_range.mpr (by omega))
  have hNpos : 0 < ∏ i ∈ Finset.range (m + 2), (3 * 2 ^ m * n * mult i + 1) :=
    Finset.prod_pos (fun i _ => Nat.succ_pos _)
  have h1 := Nat.le_of_dvd hNpos hq0
  have h2 : n ≤ 3 * 2 ^ m * n * mult 0 := by
    have h' : mult 0 = 1 := rfl
    rw [h', mul_one]
    first | exact Nat.le_mul_of_pos_left n hs | nlinarith
  have hBB : B < B := lt_of_lt_of_le hnB (h2.trans ((Nat.le_succ _).trans (h1.trans hle)))
  exact lt_irrefl _ hBB
