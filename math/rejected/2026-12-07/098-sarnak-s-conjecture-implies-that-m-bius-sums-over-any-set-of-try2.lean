-- @@ Hyp
open Filter Topology Finset

/-- Sarnak's Möbius disjointness conjecture: for every topological dynamical system
`(X, T)` with `X` a compact metric space, `T` continuous and of zero topological entropy,
every continuous observable `f : X → ℝ` and every starting point `x`, the Möbius function
is asymptotically orthogonal to the sequence `n ↦ f (T^[n] x)`:
`(1/N) ∑_{n < N} μ(n) f(Tⁿ x) → 0`.
(Real-valued `f` is equivalent to complex-valued `f`, by taking real and imaginary parts.) -/
def Hypothesis : Prop :=
  ∀ (X : Type) [MetricSpace X] [CompactSpace X] (T : X → X),
    Continuous T →
    Dynamics.coverEntropy T Set.univ = 0 →
    ∀ (f : X → ℝ), Continuous f → ∀ x : X,
      Tendsto
        (fun N : ℕ => (1 / (N : ℝ)) *
          ∑ n ∈ range N, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * f (T^[n] x))
        atTop (𝓝 0)

-- @@ Stmt
open Filter Topology Finset

open Classical in
/-- The set of words of length `L` occurring as contiguous blocks of `a`. -/
def wordsOf (a : ℕ → Bool) (L : ℕ) : Finset (Fin L → Bool) :=
  Finset.univ.filter (fun w : Fin L → Bool => ∃ j : ℕ, ∀ i : Fin L, w i = a (j + i))

/-- Block (subword) complexity of a binary sequence. -/
def blockComplexity (a : ℕ → Bool) (L : ℕ) : ℕ := (wordsOf a L).card

/-- If a set of naturals (given by its indicator `a`) has subexponential block complexity,
then the Möbius function has mean zero on it. -/
def Result : Prop :=
  ∀ a : ℕ → Bool,
    (∀ ε : ℝ, 0 < ε → ∀ᶠ L in atTop, (blockComplexity a L : ℝ) ≤ Real.exp (ε * L)) →
    Tendsto
      (fun N : ℕ => (1 / (N : ℝ)) *
        ∑ n ∈ range N, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * (if a n then 1 else 0))
      atTop (𝓝 0)

-- @@ Proof
open Filter Topology Finset

def InLang (a : ℕ → Bool) (ω : ℕ → Bool) : Prop :=
  ∀ m : ℕ, ∃ j : ℕ, ∀ i : Fin m, ω i = a (j + i)

structure Pt (a : ℕ → Bool) : Type where
  val : ℕ → Bool
  mem : InLang a val

theorem Pt.val_inj' (a : ℕ → Bool) : Function.Injective (Pt.val : Pt a → ℕ → Bool) := by
  rintro ⟨x, hx⟩ ⟨y, hy⟩ h
  obtain rfl : x = y := h
  rfl

instance Pt.instMetric (a : ℕ → Bool) : MetricSpace (Pt a) :=
  MetricSpace.induced Pt.val (Pt.val_inj' a) PiNat.metricSpace

theorem a_mem (a : ℕ → Bool) : InLang a a := by
  intro m
  exact ⟨0, fun i => by rw [Nat.zero_add]⟩

def a₀ (a : ℕ → Bool) : Pt a := ⟨a, a_mem a⟩

theorem shift_mem {a ω : ℕ → Bool} (h : InLang a ω) : InLang a (fun i => ω (i + 1)) := by
  intro m
  obtain ⟨j, hj⟩ := h (m + 1)
  refine ⟨j + 1, fun i => ?_⟩
  show ω ((i : ℕ) + 1) = a (j + 1 + (i : ℕ))
  calc ω ((i : ℕ) + 1) = a (j + ((i : ℕ) + 1)) := hj ⟨(i : ℕ) + 1, Nat.succ_lt_succ i.isLt⟩
    _ = a (j + 1 + (i : ℕ)) := by congr 1; omega

def shift (a : ℕ → Bool) : Pt a → Pt a := fun x => ⟨fun i => x.val (i + 1), shift_mem x.mem⟩

theorem iter_val (a : ℕ → Bool) (k : ℕ) (x : Pt a) (i : ℕ) :
    ((shift a)^[k] x).val i = x.val (k + i) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    show x.val (k + i + 1) = x.val (k + 1 + i)
    congr 1
    omega

theorem langSet_closed (a : ℕ → Bool) : IsClosed {ω : ℕ → Bool | InLang a ω} := by
  have : {ω : ℕ → Bool | InLang a ω} = ⋂ m : ℕ, (fun ω : ℕ → Bool => fun i : Fin m => ω i) ⁻¹'
      {w : Fin m → Bool | ∃ j : ℕ, ∀ i : Fin m, w i = a (j + i)} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage, InLang]
  rw [this]
  exact isClosed_iInter fun m =>
    IsClosed.preimage (continuous_pi fun i => continuous_apply _) (isClosed_discrete _)

theorem pt_range (a : ℕ → Bool) :
    Set.range (Pt.val : Pt a → ℕ → Bool) = {ω : ℕ → Bool | InLang a ω} := by
  ext ω
  constructor
  · rintro ⟨x, rfl⟩
    exact x.mem
  · intro h
    exact ⟨⟨ω, h⟩, rfl⟩

theorem pt_inducing (a : ℕ → Bool) : Topology.IsInducing (Pt.val : Pt a → ℕ → Bool) := ⟨rfl⟩

instance Pt.instCompact (a : ℕ → Bool) : CompactSpace (Pt a) := by
  have hind := pt_inducing a
  exact ⟨by rw [hind.isCompact_iff, Set.image_univ, pt_range]; exact (langSet_closed a).isCompact⟩

def W (a : ℕ → Bool) (m : ℕ) : SetRel (Pt a) (Pt a) :=
  {p : Pt a × Pt a | ∀ i < m, p.1.val i = p.2.val i}

instance W.instSymm (a : ℕ → Bool) (m : ℕ) : (W a m).IsSymm :=
  ⟨by
    intro x y h i hi
    have h' : ∀ i < m, x.val i = y.val i := h
    exact (h' i hi).symm⟩

theorem W_sub (a : ℕ → Bool) (U : SetRel (Pt a) (Pt a)) (hU : U ∈ uniformity (Pt a)) :
    ∃ m, W a m ⊆ U := by
  obtain ⟨ε, hε, hU'⟩ := Metric.mem_uniformity_dist.1 hU
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨m, ?_⟩
  rintro ⟨x, y⟩ hxy
  apply hU'
  have h1 : x.val ∈ PiNat.cylinder y.val m := hxy
  have h2 := PiNat.mem_cylinder_iff_dist_le.1 h1
  exact lt_of_le_of_lt h2 hm

theorem exists_cover (a : ℕ → Bool) (m n : ℕ) :
    ∃ s : Finset (Pt a), s.card ≤ blockComplexity a (m + n) ∧
      Dynamics.IsDynCoverOf (shift a) Set.univ (W a m) n (s : Set (Pt a)) := by
  classical
  set L := m + n with hL
  let rep : (Fin L → Bool) → Pt a := fun w =>
    if h : ∃ j : ℕ, ∀ i : Fin L, w i = a (j + i) then (shift a)^[h.choose] (a₀ a) else a₀ a
  refine ⟨(wordsOf a L).image rep, Finset.card_image_le, ?_⟩
  intro y _
  obtain ⟨j, hj⟩ := y.mem L
  let w : Fin L → Bool := fun i => y.val i
  have hw : ∃ j : ℕ, ∀ i : Fin L, w i = a (j + i) := ⟨j, hj⟩
  have hwmem : w ∈ wordsOf a L := by
    simp only [wordsOf, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hw
  have hrep : rep w = (shift a)^[hw.choose] (a₀ a) := dif_pos hw
  have hagree : ∀ t < L, (rep w).val t = y.val t := by
    intro t ht
    rw [hrep, iter_val]
    have := hw.choose_spec ⟨t, ht⟩
    exact this.symm
  refine ⟨rep w, Finset.mem_coe.2 (Finset.mem_image_of_mem _ hwmem), ?_⟩
  show (y, rep w) ∈ Dynamics.dynEntourage (shift a) (W a m) n
  rw [Dynamics.mem_dynEntourage]
  intro k hk
  show ∀ i < m, ((shift a)^[k] y).val i = ((shift a)^[k] (rep w)).val i
  intro i hi
  rw [iter_val, iter_val]
  exact (hagree (k + i) (by omega)).symm

theorem ereal_bound (c n : ℕ) (hn : 0 < n) (ε : ℝ) (hc : (c : ℝ) ≤ Real.exp (ε * n)) :
    ENNReal.log (c : ENNReal) / (n : EReal) ≤ (ε : EReal) := by
  have h1 : ENNReal.log (c : ENNReal) ≤ ((ε * n : ℝ) : EReal) := by
    have h2 : (c : ENNReal) ≤ ENNReal.ofReal (Real.exp (ε * n)) := by
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal hc
    have h3 : ENNReal.log (c : ENNReal) ≤ ENNReal.log (ENNReal.ofReal (Real.exp (ε * n))) := by
      exact ENNReal.log_monotone h2
    rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp] at h3
    exact h3
  have hn' : (0 : EReal) < (n : EReal) := by
    exact_mod_cast hn
  have hnt : (n : EReal) ≠ ⊤ := by
    exact EReal.natCast_ne_top n
  have key : ENNReal.log (c : ENNReal) ≤ (n : EReal) * (ε : EReal) := by
    have he : ((ε * n : ℝ) : EReal) = (n : EReal) * (ε : EReal) := by
      rw [show ε * (n : ℝ) = (n : ℝ) * ε by ring, EReal.coe_mul]
      rfl
    rw [← he]
    exact h1
  exact (EReal.div_le_iff_le_mul hn' hnt).2 key

theorem entropy_zero (a : ℕ → Bool)
    (hp : ∀ ε : ℝ, 0 < ε → ∀ᶠ L in atTop, (blockComplexity a L : ℝ) ≤ Real.exp (ε * L)) :
    Dynamics.coverEntropy (shift a) Set.univ = 0 := by
  apply le_antisymm
  · try unfold Dynamics.coverEntropy
    refine iSup₂_le fun U hU => ?_
    obtain ⟨m, hm⟩ := W_sub a U hU
    have hbound : ∀ ε : ℝ, 0 < ε →
        Dynamics.coverEntropyEntourage (shift a) Set.univ U ≤ (ε : EReal) := by
      intro ε hε
      obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1 (hp (ε / 2) (by positivity))
      obtain ⟨n, hn, hL, hmn⟩ : ∃ n : ℕ, 0 < n ∧ N0 ≤ m + n ∧ m ≤ n :=
        ⟨max N0 m + 1, by omega, by omega, by omega⟩
      obtain ⟨s, hs_card, hs_cover⟩ := exists_cover a m n
      have hle1 := hs_cover.coverEntropyEntourage_le_log_card_div (Set.mapsTo_univ _ _) hn.ne'
      refine le_trans ?_ (le_trans hle1 ?_)
      · apply Dynamics.coverEntropyEntourage_antitone (shift a) Set.univ
        refine fun p hp' => ?_
        obtain ⟨y, hxy, hyz⟩ := hp'
        apply hm
        have hxy' : ∀ i < m, p.1.val i = y.val i := hxy
        have hyz' : ∀ i < m, y.val i = p.2.val i := hyz
        show ∀ i < m, p.1.val i = p.2.val i
        intro i hi
        exact (hxy' i hi).trans (hyz' i hi)
      · refine ereal_bound _ _ hn ε ?_
        have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
        calc (s.card : ℝ) ≤ (blockComplexity a (m + n) : ℝ) := by exact_mod_cast hs_card
          _ ≤ Real.exp (ε / 2 * ((m + n : ℕ) : ℝ)) := hN0 _ hL
          _ ≤ Real.exp (ε * n) := by
            apply Real.exp_le_exp.2
            push_cast
            nlinarith [mul_le_mul_of_nonneg_left hmn' hε.le]
    by_contra hcon
    push_neg at hcon
    obtain ⟨r, hr0, hrE⟩ := EReal.lt_iff_exists_real_btwn.1 hcon
    have hr : (0 : ℝ) < r := by
      exact EReal.coe_pos.1 hr0
    have h1 := hbound (r / 2) (by positivity)
    have h2 : ((r / 2 : ℝ) : EReal) < (r : EReal) := EReal.coe_lt_coe_iff.2 (by linarith)
    exact lt_irrefl _ ((hrE.trans_le h1).trans h2)
  · exact Dynamics.coverEntropy_nonneg (shift a) ⟨a₀ a, Set.mem_univ _⟩

theorem main : Hypothesis → Result := by
  intro h a hp
  have hind := pt_inducing a
  have hT : Continuous (shift a) := by
    rw [hind.continuous_iff]
    show Continuous (fun x : Pt a => fun i : ℕ => x.val (i + 1))
    exact continuous_pi fun i => (continuous_apply (i + 1)).comp hind.continuous
  have hf : Continuous (fun x : Pt a => if x.val 0 then (1 : ℝ) else 0) := by
    have : (fun x : Pt a => if x.val 0 then (1 : ℝ) else 0) =
        (fun b : Bool => if b then (1 : ℝ) else 0) ∘ (fun ω : ℕ → Bool => ω 0) ∘ Pt.val := rfl
    rw [this]
    exact continuous_of_discreteTopology.comp ((continuous_apply 0).comp hind.continuous)
  have H := h (Pt a) (shift a) hT (entropy_zero a hp) _ hf (a₀ a)
  refine Filter.Tendsto.congr (fun N => ?_) H
  congr 1
  refine Finset.sum_congr rfl (fun n _ => ?_)
  show ((ArithmeticFunction.moebius n : ℤ) : ℝ) *
      (if ((shift a)^[n] (a₀ a)).val 0 then (1 : ℝ) else 0) =
      ((ArithmeticFunction.moebius n : ℤ) : ℝ) * (if a n then 1 else 0)
  rw [iter_val]
  rfl
