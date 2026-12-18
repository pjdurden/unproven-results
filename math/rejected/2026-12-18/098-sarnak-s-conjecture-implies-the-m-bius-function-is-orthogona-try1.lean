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

/-- The Möbius function is asymptotically orthogonal to every periodic real sequence. -/
def Result : Prop :=
  ∀ (g : ℕ → ℝ) (q : ℕ), 0 < q → (∀ n, g (n + q) = g n) →
    Tendsto
      (fun N : ℕ => (1 / (N : ℝ)) *
        ∑ n ∈ range N, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * g n)
      atTop (𝓝 0)

-- @@ Proof
open Filter Topology Finset

def Cyc (q : ℕ) : Type := Fin q

instance instFintypeCyc (q : ℕ) : Fintype (Cyc q) := inferInstanceAs (Fintype (Fin q))

instance instMetricSpaceCyc (q : ℕ) : MetricSpace (Cyc q) :=
  MetricSpace.induced (fun i : Cyc q => ((@Fin.val q i : ℕ) : ℝ))
    (fun a b h => by exact Fin.ext (Nat.cast_injective h)) inferInstance

def rot (q : ℕ) (hq : 0 < q) (i : Cyc q) : Cyc q :=
  (⟨(@Fin.val q i + 1) % q, Nat.mod_lt _ hq⟩ : Fin q)

def c0 (q : ℕ) (hq : 0 < q) : Cyc q := (⟨0, hq⟩ : Fin q)

lemma rot_val (q : ℕ) (hq : 0 < q) (i : Cyc q) :
    @Fin.val q (rot q hq i) = (@Fin.val q i + 1) % q := rfl

lemma rot_iter (q : ℕ) (hq : 0 < q) (n : ℕ) (i : Cyc q) :
    @Fin.val q ((rot q hq)^[n] i) = (@Fin.val q i + n) % q := by
  induction n with
  | zero =>
    rw [Function.iterate_zero_apply, Nat.add_zero, Nat.mod_eq_of_lt (@Fin.isLt q i)]
  | succ n ih =>
    rw [Function.iterate_succ_apply', rot_val, ih, Nat.mod_add_mod, Nat.add_assoc]

lemma rot_iter_zero (q : ℕ) (hq : 0 < q) (n : ℕ) :
    @Fin.val q ((rot q hq)^[n] (c0 q hq)) = n % q := by
  rw [rot_iter]
  show (0 + n) % q = n % q
  rw [Nat.zero_add]

lemma periodic_mod (g : ℕ → ℝ) (q : ℕ) (hg : ∀ n, g (n + q) = g n) (n : ℕ) :
    g (n % q) = g n := by
  have h : ∀ k m, g (m + q * k) = g m := by
    intro k
    induction k with
    | zero => intro m; simp
    | succ k ih =>
      intro m
      rw [Nat.mul_add, Nat.mul_one, ← Nat.add_assoc, hg, ih]
  conv_rhs => rw [← Nat.mod_add_div n q]
  rw [h]

theorem coverEntropy_fintype_eq_zero {X : Type} [MetricSpace X] [Fintype X] (x0 : X)
    (T : X → X) : Dynamics.coverEntropy T Set.univ = 0 := by
  have : Nonempty X := ⟨x0⟩
  have hK0 : ((Fintype.card X : ℕ) : ENNReal) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hKtop : ((Fintype.card X : ℕ) : ENNReal) ≠ ⊤ := by
    first
    | exact ENNReal.natCast_ne_top _
    | exact ENNReal.nat_ne_top _
  have hLtop : ENNReal.log ((Fintype.card X : ℕ) : ENNReal) ≠ ⊤ :=
    fun h => hKtop (ENNReal.log_eq_top_iff.mp h)
  have hLbot : ENNReal.log ((Fintype.card X : ℕ) : ENNReal) ≠ ⊥ :=
    fun h => hK0 (ENNReal.log_eq_bot_iff.mp h)
  obtain ⟨r, hr⟩ : ∃ r : ℝ, (r : EReal) = ENNReal.log ((Fintype.card X : ℕ) : ENNReal) :=
    ⟨_, EReal.coe_toReal hLtop hLbot⟩
  apply le_antisymm
  · unfold Dynamics.coverEntropy
    refine iSup₂_le fun U hU => ?_
    unfold Dynamics.coverEntropyEntourage
    have hmin : ∀ n : ℕ, Dynamics.coverMincard T Set.univ U n ≤ (Fintype.card X : ENat) := by
      intro n
      have hdiag : ∀ y : X, (y, y) ∈ Dynamics.dynEntourage T U n := by
        intro y
        first
        | exact (Dynamics.mem_dynEntourage).2 fun k _ => refl_mem_uniformity hU
        | (simp only [Dynamics.dynEntourage, Set.mem_iInter, Set.mem_preimage]
           intro k _
           rw [Prod.map_iterate]
           exact refl_mem_uniformity hU)
      have hcov : Dynamics.IsDynCoverOf T Set.univ U n ((Finset.univ : Finset X) : Set X) := by
        unfold Dynamics.IsDynCoverOf
        intro y _
        first
        | exact ⟨y, Finset.mem_coe.2 (Finset.mem_univ y), hdiag y⟩
        | (rw [Set.mem_iUnion₂]
           exact ⟨y, Finset.mem_coe.2 (Finset.mem_univ y), hdiag y⟩)
        | (simp only [Set.mem_iUnion]
           exact ⟨y, Finset.mem_coe.2 (Finset.mem_univ y), hdiag y⟩)
      have h1 : Dynamics.coverMincard T Set.univ U n ≤ ((Finset.univ : Finset X).card : ENat) := by
        first
        | exact hcov.coverMincard_le_card
        | exact Dynamics.IsDynCoverOf.coverMincard_le_card hcov
        | (unfold Dynamics.coverMincard; exact iInf₂_le (Finset.univ : Finset X) hcov)
      simpa [Finset.card_univ] using h1
    have hg : Tendsto (fun n : ℕ => ((r / n : ℝ) : EReal)) atTop (𝓝 0) := by
      have h1 := tendsto_const_div_atTop_nhds_zero_nat r
      have h2 := (continuous_coe_real_ereal.tendsto 0).comp h1
      rw [EReal.coe_zero] at h2
      exact h2
    have hle : ∀ᶠ n : ℕ in atTop,
        ENNReal.log (Dynamics.coverMincard T Set.univ U n) / (n : EReal)
          ≤ ((r / n : ℝ) : EReal) := by
      filter_upwards with n
      have hc : (Dynamics.coverMincard T Set.univ U n : ENNReal)
          ≤ ((Fintype.card X : ℕ) : ENNReal) := by
        have h2 := ENat.toENNReal_le.mpr (hmin n)
        first
        | simpa using h2
        | (rw [ENat.toENNReal_coe] at h2; exact h2)
        | exact_mod_cast hmin n
      have hlog : ENNReal.log (Dynamics.coverMincard T Set.univ U n) ≤ (r : EReal) := by
        rw [hr]
        first
        | exact ENNReal.log_monotone hc
        | exact ENNReal.log_le_log_iff.mpr hc
      have hn' : ((n : ℝ) : EReal) = (n : EReal) := by
        first
        | rfl
        | norm_cast
        | simp
      have hnpos : (0 : EReal) ≤ (n : EReal) := by
        rw [← hn']
        exact EReal.coe_nonneg.mpr (Nat.cast_nonneg n)
      rw [EReal.coe_div, hn']
      first
      | exact EReal.div_le_div_right_of_nonneg hnpos hlog
      | exact EReal.monotone_div_right_of_nonneg hnpos hlog
    exact (Filter.limsup_le_limsup hle).trans hg.limsup_eq.le
  · first
    | exact Dynamics.coverEntropy_nonneg T ⟨x0, Set.mem_univ _⟩
    | exact Dynamics.coverEntropy_nonneg T Set.univ_nonempty

theorem main : Hypothesis → Result := by
  intro H g q hq hg
  have hD : DiscreteTopology (Cyc q) := inferInstance
  have hT : Continuous (rot q hq) := continuous_of_discreteTopology
  have hE : Dynamics.coverEntropy (rot q hq) Set.univ = 0 :=
    coverEntropy_fintype_eq_zero (c0 q hq) (rot q hq)
  have hf : Continuous (fun i : Cyc q => g (@Fin.val q i)) := continuous_of_discreteTopology
  have key := H (Cyc q) (rot q hq) hT hE (fun i : Cyc q => g (@Fin.val q i)) hf (c0 q hq)
  have hgn : ∀ n : ℕ, g (@Fin.val q ((rot q hq)^[n] (c0 q hq))) = g n := by
    intro n
    rw [rot_iter_zero, periodic_mod g q hg]
  simpa only [hgn] using key
