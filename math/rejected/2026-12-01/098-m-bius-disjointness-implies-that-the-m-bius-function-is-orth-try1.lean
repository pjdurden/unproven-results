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
  ∀ (q : ℕ), 0 < q → ∀ (a : ℕ → ℝ), (∀ n, a (n + q) = a n) →
    Tendsto (fun N : ℕ => (1 / (N : ℝ)) *
      ∑ n ∈ range N, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * a n) atTop (𝓝 0)

-- @@ Proof
open Filter Topology Finset

theorem ereal_const_div_tendsto (b : EReal) (hb1 : b ≠ ⊥) (hb2 : b ≠ ⊤) :
    Tendsto (fun n : ℕ => b / (n : EReal)) atTop (𝓝 0) :=
  EReal.tendsto_const_div_atTop_nhds_zero_nat hb1 hb2

theorem coverEntropy_finite_eq_zero {X : Type} [MetricSpace X] [Fintype X] [Nonempty X]
    (T : X → X) (hT : Continuous T) : Dynamics.coverEntropy T Set.univ = 0 := by
  have hTu : UniformContinuous T := CompactSpace.uniformContinuous_of_continuous hT
  have hbound : ∀ U ∈ uniformity X, ∀ n : ℕ,
      Dynamics.coverMincard T Set.univ U n ≤ ((Fintype.card X : ℕ) : ENat) := by
    intro U hU n
    have hcov : Dynamics.IsDynCoverOf T Set.univ U n ((Finset.univ : Finset X) : Set X) := by
      unfold Dynamics.IsDynCoverOf
      intro y _
      have hV : Dynamics.dynEntourage T U n ∈ uniformity X :=
        Dynamics.dynEntourage_mem_uniformity hTu hU n
      first
      | exact ⟨y, Finset.mem_coe.2 (Finset.mem_univ y), refl_mem_uniformity hV⟩
      | exact Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_univ y)) (refl_mem_uniformity hV)
    simpa using hcov.coverMincard_le_card
  have hc0 : ENat.toENNReal ((Fintype.card X : ℕ) : ENat) ≠ 0 := by simp
  have hct : ENat.toENNReal ((Fintype.card X : ℕ) : ENat) ≠ ⊤ := by simp
  have ha1 : ENNReal.log (ENat.toENNReal ((Fintype.card X : ℕ) : ENat)) ≠ ⊥ := by
    first
    | (rw [Ne, ENNReal.log_eq_bot_iff]; exact hc0)
    | simp [ENNReal.log_eq_bot_iff, hc0]
  have ha2 : ENNReal.log (ENat.toENNReal ((Fintype.card X : ℕ) : ENat)) ≠ ⊤ := by
    first
    | (rw [Ne, ENNReal.log_eq_top_iff]; exact hct)
    | simp [ENNReal.log_eq_top_iff, hct]
  apply le_antisymm
  · unfold Dynamics.coverEntropy
    refine iSup₂_le fun U hU => ?_
    unfold Dynamics.coverEntropyEntourage
    calc _ ≤ Filter.limsup (fun n : ℕ =>
            ENNReal.log (ENat.toENNReal ((Fintype.card X : ℕ) : ENat)) / (n : EReal)) atTop := by
          refine Filter.limsup_le_limsup (Filter.Eventually.of_forall fun n => ?_)
          have hm := hbound U hU n
          have hlog : ENNReal.log (ENat.toENNReal (Dynamics.coverMincard T Set.univ U n)) ≤
              ENNReal.log (ENat.toENNReal ((Fintype.card X : ℕ) : ENat)) := by
            first
            | exact ENNReal.log_monotone (ENat.toENNReal_le.2 hm)
            | exact ENNReal.log_le_log_iff.2 (ENat.toENNReal_le.2 hm)
            | exact ENNReal.log_monotone (by exact_mod_cast hm)
          have hn0 : (0 : EReal) ≤ (n : EReal) := by
            first
            | exact Nat.cast_nonneg' n
            | exact Nat.cast_nonneg n
            | positivity
            | simp
          first
          | exact EReal.div_le_div_right_of_nonneg hn0 hlog
          | exact EReal.monotone_div_right_of_nonneg hn0 hlog
          | gcongr
      _ = 0 := (ereal_const_div_tendsto _ ha1 ha2).limsup_eq
  · first
    | exact Dynamics.coverEntropy_nonneg T Set.univ_nonempty
    | exact le_trans (Dynamics.coverEntropyEntourage_nonneg T Set.univ_nonempty Set.univ)
        (Dynamics.coverEntropyEntourage_le_coverEntropy T Set.univ Filter.univ_mem)

/-- The cyclic space `{0, ..., q-1}` with the metric inherited from `ℝ`. -/
def Cyc (q : ℕ) : Type := Fin q

instance Cyc.instFintype (q : ℕ) : Fintype (Cyc q) := inferInstanceAs (Fintype (Fin q))

instance Cyc.instMetricSpace (q : ℕ) : MetricSpace (Cyc q) :=
  MetricSpace.induced (fun i : Cyc q => ((@Fin.val q i : ℕ) : ℝ))
    (fun a b h => @Fin.ext q a b (Nat.cast_injective h)) inferInstance

theorem Cyc.dist_eq (q : ℕ) (a b : Cyc q) :
    dist a b = dist ((@Fin.val q a : ℕ) : ℝ) ((@Fin.val q b : ℕ) : ℝ) := rfl

theorem Cyc.eq_of_dist_lt (q : ℕ) (a b : Cyc q) (h : dist a b < 1) : a = b := by
  rw [Cyc.dist_eq, Real.dist_eq] at h
  rcases lt_trichotomy (@Fin.val q a) (@Fin.val q b) with hab | hab | hab
  · exfalso
    have h0 : @Fin.val q a + 1 ≤ @Fin.val q b := hab
    have h1 : ((@Fin.val q a : ℕ) : ℝ) + 1 ≤ ((@Fin.val q b : ℕ) : ℝ) := by exact_mod_cast h0
    have h2 := neg_abs_le (((@Fin.val q a : ℕ) : ℝ) - ((@Fin.val q b : ℕ) : ℝ))
    linarith
  · exact @Fin.ext q a b hab
  · exfalso
    have h0 : @Fin.val q b + 1 ≤ @Fin.val q a := hab
    have h1 : ((@Fin.val q b : ℕ) : ℝ) + 1 ≤ ((@Fin.val q a : ℕ) : ℝ) := by exact_mod_cast h0
    have h2 := le_abs_self (((@Fin.val q a : ℕ) : ℝ) - ((@Fin.val q b : ℕ) : ℝ))
    linarith

theorem Cyc.continuous_any {q : ℕ} {Y : Type} [PseudoMetricSpace Y] (g : Cyc q → Y) :
    Continuous g := by
  rw [Metric.continuous_iff]
  intro b ε hε
  refine ⟨1, one_pos, fun a ha => ?_⟩
  rw [Cyc.eq_of_dist_lt q a b ha, dist_self]
  exact hε

/-- Rotation by one step. -/
def Cyc.rot (q : ℕ) (hq : 0 < q) (i : Cyc q) : Cyc q :=
  (⟨(@Fin.val q i + 1) % q, Nat.mod_lt _ hq⟩ : Fin q)

def Cyc.zero (q : ℕ) (hq : 0 < q) : Cyc q := (⟨0, hq⟩ : Fin q)

theorem Cyc.iter_val (q : ℕ) (hq : 0 < q) (n : ℕ) :
    @Fin.val q ((Cyc.rot q hq)^[n] (Cyc.zero q hq)) = n % q := by
  induction n with
  | zero =>
    show (0 : ℕ) = 0 % q
    exact (Nat.zero_mod q).symm
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    show (@Fin.val q ((Cyc.rot q hq)^[n] (Cyc.zero q hq)) + 1) % q = (n + 1) % q
    rw [ih, Nat.mod_add_mod]

theorem main : Hypothesis → Result := by
  intro hyp
  unfold Hypothesis at hyp
  unfold Result
  intro q hq a ha
  have hper : ∀ j r, a (r + q * j) = a r := by
    intro j
    induction j with
    | zero => intro r; simp
    | succ j ih =>
      intro r
      have e : r + q * (j + 1) = (r + q * j) + q := by ring
      rw [e, ha, ih]
  have hmod : ∀ n, a (n % q) = a n := by
    intro n
    have h := hper (n / q) (n % q)
    rw [Nat.mod_add_div] at h
    exact h.symm
  haveI : Nonempty (Cyc q) := ⟨Cyc.zero q hq⟩
  have hT : Continuous (Cyc.rot q hq) := Cyc.continuous_any _
  have hf : Continuous (fun i : Cyc q => a (@Fin.val q i)) := Cyc.continuous_any _
  have h := hyp (Cyc q) (Cyc.rot q hq) hT (coverEntropy_finite_eq_zero _ hT)
    (fun i : Cyc q => a (@Fin.val q i)) hf (Cyc.zero q hq)
  refine Filter.Tendsto.congr (fun N => ?_) h
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  show ((ArithmeticFunction.moebius n : ℤ) : ℝ) *
      a (@Fin.val q ((Cyc.rot q hq)^[n] (Cyc.zero q hq))) =
    ((ArithmeticFunction.moebius n : ℤ) : ℝ) * a n
  rw [Cyc.iter_val q hq n, hmod]
