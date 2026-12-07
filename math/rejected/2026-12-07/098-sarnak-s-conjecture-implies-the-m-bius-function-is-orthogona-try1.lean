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

/-- The Möbius function is asymptotically orthogonal to every periodic real sequence:
for every period `q ≥ 1` and every `q`-periodic `c : ℕ → ℝ`,
`(1/N) ∑_{n<N} μ(n) c(n) → 0`. In particular `μ` has mean zero along every
arithmetic progression. -/
def Result : Prop :=
  ∀ (q : ℕ), 0 < q → ∀ c : ℕ → ℝ, (∀ n, c (n + q) = c n) →
    Tendsto
      (fun N : ℕ => (1 / (N : ℝ)) *
        ∑ n ∈ range N, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * c n)
      atTop (𝓝 0)

-- @@ Proof
open Filter Topology Finset

theorem coverEntropy_finite_eq_zero {X : Type} [MetricSpace X] [Finite X] [Nonempty X]
    (T : X → X) : Dynamics.coverEntropy T Set.univ = 0 := by
  haveI : Fintype X := Fintype.ofFinite X
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = (Finset.univ : Finset X).card := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; exact Finset.card_pos.2 Finset.univ_nonempty
  obtain ⟨K, hK⟩ : ∃ K : EReal, K = ENNReal.log (c : ENNReal) := ⟨_, rfl⟩
  have hK1 : K ≠ ⊤ := by
    rw [hK]
    first
    | (rw [Ne, ENNReal.log_eq_top_iff]; exact ENNReal.natCast_ne_top c)
    | simp [ENNReal.log_eq_top_iff]
  have hK2 : K ≠ ⊥ := by
    rw [hK]
    first
    | (rw [Ne, ENNReal.log_eq_bot_iff]; exact_mod_cast hc0.ne')
    | simp [ENNReal.log_eq_bot_iff, hc0.ne']
  have hv : Tendsto (fun n : ℕ => ((K.toReal / (n : ℝ) : ℝ) : EReal)) atTop (𝓝 0) := by
    have h := tendsto_const_div_atTop_nhds_zero_nat K.toReal
    have h3 : Tendsto (fun n : ℕ => ((K.toReal / (n : ℝ) : ℝ) : EReal)) atTop
        (𝓝 ((0 : ℝ) : EReal)) := by
      first
      | exact EReal.tendsto_coe.2 h
      | exact (continuous_coe_real_ereal.tendsto 0).comp h
    rwa [EReal.coe_zero] at h3
  apply le_antisymm
  · unfold Dynamics.coverEntropy
    refine iSup₂_le fun U hU => ?_
    have hcov : ∀ n : ℕ, Dynamics.coverMincard T Set.univ U n ≤ (c : ENat) := by
      intro n
      have hself : ∀ y : X, (y, y) ∈ Dynamics.dynEntourage T U n := by
        intro y
        first
        | exact Dynamics.mem_dynEntourage.2 (fun k _ => refl_mem_uniformity hU)
        | (simp only [Dynamics.dynEntourage, Set.mem_iInter, Set.mem_preimage, Prod.map_apply]
           intro k _
           exact refl_mem_uniformity hU)
        | simp [Dynamics.dynEntourage, refl_mem_uniformity hU]
      have h : Dynamics.IsDynCoverOf T Set.univ U n ((Finset.univ : Finset X) : Set X) := by
        intro y _
        first
        | exact ⟨y, Finset.mem_coe.2 (Finset.mem_univ y), hself y⟩
        | exact Set.mem_iUnion₂.2 ⟨y, Finset.mem_coe.2 (Finset.mem_univ y), hself y⟩
        | exact Set.mem_iUnion₂.2 ⟨y, Finset.mem_coe.2 (Finset.mem_univ y),
            UniformSpace.mem_ball_self y (hself y)⟩
        | (refine Set.mem_iUnion₂.2 ⟨y, Finset.mem_coe.2 (Finset.mem_univ y), ?_⟩
           simpa [UniformSpace.ball] using hself y)
      rw [hc]
      exact h.coverMincard_le_card
    unfold Dynamics.coverEntropyEntourage
    refine le_trans (Filter.limsup_le_limsup
      (v := fun n : ℕ => ((K.toReal / (n : ℝ) : ℝ) : EReal)) ?_) (le_of_eq hv.limsup_eq)
    filter_upwards [Filter.eventually_ge_atTop 1] with n _hn
    have hn0 : (0 : EReal) ≤ (n : EReal) := by
      first
      | exact Nat.cast_nonneg' n
      | exact_mod_cast (EReal.coe_nonneg.2 (Nat.cast_nonneg n) : (0 : EReal) ≤ ((n : ℝ) : EReal))
      | positivity
      | simp
    have hR : ((K.toReal / (n : ℝ) : ℝ) : EReal) = K / (n : EReal) := by
      rw [EReal.coe_div, EReal.coe_toReal hK1 hK2]
      all_goals (first | norm_cast | simp | rfl)
    have hle : ((Dynamics.coverMincard T Set.univ U n : ENat) : ENNReal) ≤ ((c : ℕ) : ENNReal) := by
      have h1 := hcov n
      first
      | exact_mod_cast h1
      | simpa using ENat.toENNReal_le.2 h1
    have hlog : ENNReal.log ((Dynamics.coverMincard T Set.univ U n : ENat) : ENNReal) ≤ K := by
      rw [hK]
      first
      | exact ENNReal.log_monotone hle
      | exact ENNReal.log_le_log hle
      | exact (ENNReal.log_le_log_iff).2 hle
    rw [hR]
    first
    | exact EReal.div_le_div_right_of_nonneg hn0 hlog
    | exact EReal.monotone_div_right_of_nonneg hn0 hlog
    | gcongr
  · first
    | exact Dynamics.coverEntropy_nonneg T Set.univ_nonempty
    | exact Dynamics.coverEntropy_nonneg T Set.univ Set.univ_nonempty
    | exact (Dynamics.coverEntropyEntourage_nonneg T Set.univ_nonempty Set.univ).trans
        (Dynamics.coverEntropyEntourage_le_coverEntropy T Set.univ Filter.univ_mem)
    | (unfold Dynamics.coverEntropy
       exact le_iSup₂_of_le (Set.univ : Set (X × X)) Filter.univ_mem
         (Dynamics.coverEntropyEntourage_nonneg T Set.univ_nonempty _))

/-- The cyclic rotation `i ↦ (i + 1) mod q` on `{0, …, q-1} ⊆ ℕ`. -/
def rot (q : ℕ) (hq : 0 < q) : Set.Iio q → Set.Iio q :=
  fun i => ⟨(i.1 + 1) % q, Set.mem_Iio.2 (Nat.mod_lt _ hq)⟩

theorem rot_iter (q : ℕ) (hq : 0 < q) (n : ℕ) :
    ((rot q hq)^[n] ⟨0, Set.mem_Iio.2 hq⟩).1 = n % q := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    show (((rot q hq)^[n] ⟨0, Set.mem_Iio.2 hq⟩).1 + 1) % q = (n + 1) % q
    rw [ih, Nat.mod_add_mod]

theorem main : Hypothesis → Result := by
  intro H q hq c hc
  have hper : ∀ m r : ℕ, c (r + q * m) = c r := by
    intro m r
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show r + q * (m + 1) = (r + q * m) + q by ring, hc, ih]
  have hmod : ∀ n : ℕ, c (n % q) = c n := by
    intro n
    have h := hper (n / q) (n % q)
    rw [Nat.mod_add_div] at h
    exact h.symm
  have horb : ∀ n : ℕ, c ((rot q hq)^[n] ⟨0, Set.mem_Iio.2 hq⟩).1 = c n := by
    intro n
    rw [rot_iter q hq n]
    exact hmod n
  have : Finite (Set.Iio q) := (Set.finite_Iio q).to_subtype
  have : Nonempty (Set.Iio q) := ⟨⟨0, Set.mem_Iio.2 hq⟩⟩
  have : CompactSpace (Set.Iio q) := by
    first
    | infer_instance
    | exact Finite.compactSpace
  have hT : Continuous (rot q hq) := continuous_of_discreteTopology
  have hf : Continuous (fun i : Set.Iio q => c i.1) := continuous_of_discreteTopology
  have hent : Dynamics.coverEntropy (rot q hq) Set.univ = 0 :=
    coverEntropy_finite_eq_zero _
  have key := H (Set.Iio q) (rot q hq) hT hent (fun i => c i.1) hf ⟨0, Set.mem_Iio.2 hq⟩
  refine (Filter.tendsto_congr (fun N => ?_)).1 key
  first
  | (congr 1
     refine Finset.sum_congr rfl fun n _ => ?_
     first
     | exact congrArg (fun t => ((ArithmeticFunction.moebius n : ℤ) : ℝ) * t) (horb n)
     | rw [horb n]
     | simp only [horb])
  | simp only [horb]
