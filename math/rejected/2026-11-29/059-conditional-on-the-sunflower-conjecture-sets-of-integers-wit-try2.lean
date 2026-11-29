-- @@ Hyp
/-- A family `S` of finite sets is a sunflower if every two distinct members
have the same intersection (the kernel `Y`). -/
def IsSunflowerFamily (S : Finset (Finset ℕ)) : Prop :=
  ∃ Y : Finset ℕ, ∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∩ B = Y

/-- Erdős–Rado sunflower conjecture: for each `r` there is a constant `C`
such that every family of more than `C ^ k` distinct `k`-element sets
contains `r` distinct sets that form a sunflower. -/
def Hypothesis : Prop :=
  ∀ r : ℕ, ∃ C : ℕ, ∀ k : ℕ, ∀ F : Finset (Finset ℕ),
    (∀ A ∈ F, A.card = k) → C ^ k < F.card →
      ∃ S : Finset (Finset ℕ), S ⊆ F ∧ S.card = r ∧ IsSunflowerFamily S

-- @@ Stmt
/-- The prime-power divisors of `n`: divisors of the form `p ^ j` with `p` prime, `j ≥ 1`. -/
def primePowDivisors (n : ℕ) : Finset ℕ := n.divisors.filter (fun d => IsPrimePow d)

/-- `bigOmega n` is the number of prime-power divisors of `n`; for `n ≥ 1` this equals
the number of prime factors of `n` counted with multiplicity. -/
def bigOmega (n : ℕ) : ℕ := (primePowDivisors n).card

/-- A set of integers in which the gcds of any two distinct members all coincide. -/
def GcdSunflower (S : Finset ℕ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a ≠ b → c ≠ d → Nat.gcd a b = Nat.gcd c d

/-- For each `r` there is `D ≥ 1` such that every finite set `N` of positive integers
containing no `r` members with all pairwise gcds equal satisfies
`∑_{n ∈ N} D ^ (-Ω(n)) ≤ 2`. -/
def Result : Prop :=
  ∀ r : ℕ, ∃ D : ℕ, 0 < D ∧ ∀ N : Finset ℕ, (∀ n ∈ N, 0 < n) →
    (∀ S ⊆ N, S.card = r → ¬ GcdSunflower S) →
      ∑ n ∈ N, (1 : ℝ) / (D : ℝ) ^ bigOmega n ≤ 2

-- @@ Proof
lemma ipp (p k : ℕ) (hp : Nat.Prime p) (hk : 0 < k) : IsPrimePow (p ^ k) := by
  first
  | exact (isPrimePow_nat_iff _).mpr ⟨p, k, hp, hk, rfl⟩
  | exact isPrimePow_nat_iff.mpr ⟨p, k, hp, hk, rfl⟩
  | exact (Nat.Prime.isPrimePow hp).pow hk.ne'
  | (unfold IsPrimePow; exact ⟨p, k, hp.prime, hk, rfl⟩)

lemma ppd_gcd {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    primePowDivisors (Nat.gcd a b) = primePowDivisors a ∩ primePowDivisors b := by
  have hg : Nat.gcd a b ≠ 0 := (Nat.gcd_pos_of_pos_left b ha).ne'
  have ha' : a ≠ 0 := ha.ne'
  have hb' : b ≠ 0 := hb.ne'
  ext x
  simp only [primePowDivisors, Finset.mem_filter, Finset.mem_inter, Nat.mem_divisors,
    Nat.dvd_gcd_iff]
  tauto

lemma ppd_inj {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : primePowDivisors a = primePowDivisors b) : a = b := by
  have key : ∀ m n : ℕ, 0 < m → 0 < n → primePowDivisors m = primePowDivisors n → m ∣ n := by
    intro m n hm hn hmn
    first
    | (rw [Nat.dvd_iff_prime_pow_dvd_dvd n m]
       intro p k hp hpk
       rcases Nat.eq_zero_or_pos k with hk | hk
       · subst hk
         simp
       · have hmem : p ^ k ∈ primePowDivisors m := by
           simp only [primePowDivisors, Finset.mem_filter, Nat.mem_divisors]
           refine ⟨⟨hpk, hm.ne'⟩, ?_⟩
           first
           | exact ipp p k hp hk
           | exact ipp p k (Nat.prime_iff.mpr hp) hk
         rw [hmn] at hmem
         simp only [primePowDivisors, Finset.mem_filter, Nat.mem_divisors] at hmem
         exact hmem.1.1)
    | (rw [← Nat.factorization_prime_le_iff_dvd hm.ne' hn.ne']
       intro p hp
       rcases Nat.eq_zero_or_pos (m.factorization p) with h0 | hpos
       · rw [h0]
         exact Nat.zero_le _
       · have hmem : p ^ m.factorization p ∈ primePowDivisors m := by
           simp only [primePowDivisors, Finset.mem_filter, Nat.mem_divisors]
           refine ⟨⟨?_, hm.ne'⟩, ipp p _ hp hpos⟩
           first
           | exact Nat.ordProj_dvd m p
           | exact Nat.ord_proj_dvd m p
         rw [hmn] at hmem
         simp only [primePowDivisors, Finset.mem_filter, Nat.mem_divisors] at hmem
         exact (hp.pow_dvd_iff_le_factorization hn.ne').mp hmem.1.1)
  exact Nat.dvd_antisymm (key a b ha hb h) (key b a hb ha h.symm)

lemma layer_bound (r C : ℕ)
    (hC : ∀ k : ℕ, ∀ F : Finset (Finset ℕ), (∀ A ∈ F, A.card = k) → C ^ k < F.card →
      ∃ S : Finset (Finset ℕ), S ⊆ F ∧ S.card = r ∧ IsSunflowerFamily S)
    (N : Finset ℕ) (hpos : ∀ n ∈ N, 0 < n)
    (hfree : ∀ S ⊆ N, S.card = r → ¬ GcdSunflower S) (k : ℕ)
    (L : Finset ℕ) (hLN : L ⊆ N) (hLk : ∀ n ∈ L, bigOmega n = k) :
    L.card ≤ C ^ k := by
  have hinj : Set.InjOn primePowDivisors (L : Set ℕ) := by
    intro a ha b hb hab
    exact ppd_inj (hpos a (hLN ha)) (hpos b (hLN hb)) hab
  by_contra hlt
  push_neg at hlt
  have hcardF : (L.image primePowDivisors).card = L.card := Finset.card_image_of_injOn hinj
  have hk : ∀ A ∈ L.image primePowDivisors, A.card = k := by
    intro A hA
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hA
    exact hLk n hn
  obtain ⟨S, hSF, hSr, hSun⟩ :=
    hC k (L.image primePowDivisors) hk (by rw [hcardF]; exact hlt)
  unfold IsSunflowerFamily at hSun
  obtain ⟨Y, hY⟩ := hSun
  obtain ⟨T, hT⟩ : ∃ T : Finset ℕ, T = L.filter (fun n => primePowDivisors n ∈ S) := ⟨_, rfl⟩
  have memT : ∀ x, x ∈ T ↔ x ∈ L ∧ primePowDivisors x ∈ S := by
    intro x
    rw [hT, Finset.mem_filter]
  have hTL : T ⊆ L := fun x hx => ((memT x).mp hx).1
  have himg : T.image primePowDivisors = S := by
    ext A
    constructor
    · intro hA
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hA
      exact ((memT n).mp hn).2
    · intro hA
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp (hSF hA)
      exact Finset.mem_image_of_mem _ ((memT n).mpr ⟨hn, hA⟩)
  have hTcard : T.card = r := by
    rw [← hSr, ← himg]
    exact (Finset.card_image_of_injOn (hinj.mono (Finset.coe_subset.mpr hTL))).symm
  refine hfree T (hTL.trans hLN) hTcard ?_
  unfold GcdSunflower
  intro a ha b hb c hc d hd hab hcd
  have pos : ∀ x ∈ T, 0 < x := fun x hx => hpos x (hLN (hTL hx))
  have inS : ∀ x ∈ T, primePowDivisors x ∈ S := fun x hx => ((memT x).mp hx).2
  have hne : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → primePowDivisors x ≠ primePowDivisors y :=
    fun x hx y hy hxy h => hxy (ppd_inj (pos x hx) (pos y hy) h)
  apply ppd_inj (Nat.gcd_pos_of_pos_left b (pos a ha)) (Nat.gcd_pos_of_pos_left d (pos c hc))
  rw [ppd_gcd (pos a ha) (pos b hb), ppd_gcd (pos c hc) (pos d hd)]
  exact (hY _ (inS a ha) _ (inS b hb) (hne a ha b hb hab)).trans
    (hY _ (inS c hc) _ (inS d hd) (hne c hc d hd hcd)).symm

lemma fiber_sum (N : Finset ℕ) (g : ℕ → ℕ) (w : ℕ → ℝ) :
    ∑ n ∈ N, w (g n) = ∑ k ∈ N.image g, ((N.filter (fun n => g n = k)).card : ℝ) * w k := by
  first
  | (rw [← Finset.sum_fiberwise_of_maps_to (fun n (hn : n ∈ N) => Finset.mem_image_of_mem g hn)]
     refine Finset.sum_congr rfl (fun k _ => ?_)
     have h : ∀ n ∈ N.filter (fun n => g n = k), w (g n) = w k := fun n hn => by
       rw [(Finset.mem_filter.mp hn).2]
     rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul])
  | (rw [Finset.sum_comp w g]
     simp only [nsmul_eq_mul])

lemma geom_half_le (n : ℕ) : ∑ i ∈ Finset.range n, (1 / (2 : ℝ)) ^ i ≤ 2 := by
  have e : ∀ m : ℕ, ∑ i ∈ Finset.range m, (1 / (2 : ℝ)) ^ i = 2 - 2 * (1 / (2 : ℝ)) ^ m := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  rw [e n]
  have : (0 : ℝ) ≤ (1 / (2 : ℝ)) ^ n := by positivity
  linarith

theorem main : Hypothesis → Result := by
  intro hH r
  obtain ⟨C, hC⟩ := hH r
  refine ⟨2 * (C + 1), by positivity, ?_⟩
  intro N hpos hfree
  have hlayer : ∀ k : ℕ,
      ((N.filter (fun n => bigOmega n = k)).card : ℝ) ≤ ((C + 1 : ℕ) : ℝ) ^ k := by
    intro k
    have h1 := layer_bound r C hC N hpos hfree k (N.filter (fun n => bigOmega n = k))
      (Finset.filter_subset _ _) (fun n hn => (Finset.mem_filter.mp hn).2)
    have h2 : C ^ k ≤ (C + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ C) k
    exact_mod_cast h1.trans h2
  have hterm : ∀ k : ℕ, ((C + 1 : ℕ) : ℝ) ^ k * ((1 : ℝ) / ((2 * (C + 1) : ℕ) : ℝ) ^ k)
      = (1 / (2 : ℝ)) ^ k := by
    intro k
    have hc : ((C + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have e : ((2 * (C + 1) : ℕ) : ℝ) = 2 * ((C + 1 : ℕ) : ℝ) := by
      first
      | (rw [Nat.cast_mul, Nat.cast_ofNat])
      | norm_num
      | (push_cast; ring)
    rw [e]
    first
    | (rw [mul_pow, one_div_pow, mul_one_div, mul_comm ((2 : ℝ) ^ k), ← div_div,
        div_self (pow_ne_zero k hc)])
    | (field_simp)
    | (field_simp; ring)
  calc ∑ n ∈ N, (1 : ℝ) / ((2 * (C + 1) : ℕ) : ℝ) ^ bigOmega n
      = ∑ k ∈ N.image bigOmega, ((N.filter (fun n => bigOmega n = k)).card : ℝ)
          * ((1 : ℝ) / ((2 * (C + 1) : ℕ) : ℝ) ^ k) :=
        fiber_sum N bigOmega (fun k => (1 : ℝ) / ((2 * (C + 1) : ℕ) : ℝ) ^ k)
    _ ≤ ∑ k ∈ N.image bigOmega, (1 / (2 : ℝ)) ^ k := by
        refine Finset.sum_le_sum (fun k _ => ?_)
        have hD : (0 : ℝ) ≤ (1 : ℝ) / ((2 * (C + 1) : ℕ) : ℝ) ^ k := by positivity
        calc ((N.filter (fun n => bigOmega n = k)).card : ℝ)
              * ((1 : ℝ) / ((2 * (C + 1) : ℕ) : ℝ) ^ k)
            ≤ ((C + 1 : ℕ) : ℝ) ^ k * ((1 : ℝ) / ((2 * (C + 1) : ℕ) : ℝ) ^ k) :=
              mul_le_mul_of_nonneg_right (hlayer k) hD
          _ = (1 / (2 : ℝ)) ^ k := hterm k
    _ ≤ ∑ k ∈ Finset.range ((N.image bigOmega).sup id + 1), (1 / (2 : ℝ)) ^ k := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro k hk
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
        · intro k _ _
          positivity
    _ ≤ 2 := geom_half_le _
