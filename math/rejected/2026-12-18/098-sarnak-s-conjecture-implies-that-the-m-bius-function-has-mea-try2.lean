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

/-- Number of distinct blocks of length `L` occurring in the 0/1 sequence `a`. -/
def blockCount (a : ℕ → Bool) (L : ℕ) : ℕ :=
  Nat.card {w : Fin L → Bool // ∃ k : ℕ, ∀ i : Fin L, a (k + i.val) = w i}

/-- The Möbius function has mean zero along every 0/1 sequence of subexponential
block complexity. -/
def Result : Prop :=
  ∀ a : ℕ → Bool,
    (∀ r : ℝ, 0 < r → ∃ L₀ : ℕ, ∀ L ≥ L₀, (blockCount a L : ℝ) ≤ Real.exp (r * L)) →
    Tendsto
      (fun N : ℕ => (1 / (N : ℝ)) *
        ∑ n ∈ range N, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * (if a n then (1 : ℝ) else 0))
      atTop (𝓝 0)

-- @@ Proof
open Filter Topology Finset

abbrev cantorMetric : MetricSpace (ℕ → Bool) := PiNat.metricSpace

attribute [local instance] cantorMetric

def shiftB (y : ℕ → Bool) : ℕ → Bool := fun i => y (i + 1)

lemma shiftB_iter (y : ℕ → Bool) (k : ℕ) : shiftB^[k] y = fun i => y (i + k) := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    funext i
    show y (i + k + 1) = y (i + (k + 1))
    rw [Nat.add_assoc]

lemma shiftB_iter_apply (y : ℕ → Bool) (k i : ℕ) : (shiftB^[k] y) i = y (i + k) := by
  rw [shiftB_iter]

lemma continuous_shiftB : Continuous shiftB := by
  have h : @Continuous (ℕ → Bool) (ℕ → Bool) Pi.topologicalSpace Pi.topologicalSpace shiftB :=
    continuous_pi fun i => continuous_apply (i + 1)
  exact h

lemma continuous_eval0 : Continuous (fun y : ℕ → Bool => y 0) := by
  have h : @Continuous (ℕ → Bool) Bool Pi.topologicalSpace _ (fun y => y 0) := continuous_apply 0
  exact h

lemma cantor_compact : CompactSpace (ℕ → Bool) := by
  have h : @CompactSpace (ℕ → Bool) Pi.topologicalSpace := inferInstance
  exact h

def orbitSet (a : ℕ → Bool) : Set (ℕ → Bool) :=
  closure (Set.range fun k => shiftB^[k] a)

lemma orbitSet_isCompact (a : ℕ → Bool) : IsCompact (orbitSet a) := by
  have := cantor_compact
  exact isClosed_closure.isCompact

lemma shiftB_mem (a : ℕ → Bool) {y : ℕ → Bool} (hy : y ∈ orbitSet a) :
    shiftB y ∈ orbitSet a := by
  apply map_mem_closure continuous_shiftB hy
  rintro _ ⟨k, rfl⟩
  exact ⟨k + 1, Function.iterate_succ_apply' shiftB k a⟩

def shiftX (a : ℕ → Bool) : orbitSet a → orbitSet a :=
  fun y => ⟨shiftB y.1, shiftB_mem a y.2⟩

lemma shiftX_iter_val (a : ℕ → Bool) (k : ℕ) (y : orbitSet a) :
    ((shiftX a)^[k] y).1 = shiftB^[k] y.1 := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
    rfl

def x0 (a : ℕ → Bool) : orbitSet a :=
  ⟨a, subset_closure (⟨0, rfl⟩ : a ∈ Set.range fun k => shiftB^[k] a)⟩

lemma x0_val (a : ℕ → Bool) : (x0 a).1 = a := rfl

abbrev Blk (a : ℕ → Bool) (L : ℕ) : Type :=
  {w : Fin L → Bool // ∃ k : ℕ, ∀ i : Fin L, a (k + i.val) = w i}

def repPt (a : ℕ → Bool) (L : ℕ) (w : Blk a L) : orbitSet a :=
  (shiftX a)^[Classical.choose w.2] (x0 a)

lemma repPt_apply (a : ℕ → Bool) (L : ℕ) (w : Blk a L) (i : ℕ) :
    (repPt a L w).1 i = a (i + Classical.choose w.2) := by
  have h1 : (repPt a L w).1 = shiftB^[Classical.choose w.2] a := shiftX_iter_val a _ (x0 a)
  rw [h1, shiftB_iter_apply]

lemma close_of_agree (a : ℕ → Bool) {p q : orbitSet a} {m : ℕ}
    (h : ∀ i < m, p.1 i = q.1 i) : dist p q ≤ (1 / 2 : ℝ) ^ m := by
  rw [Subtype.dist_eq]
  exact PiNat.mem_cylinder_iff_dist_le.mp (PiNat.mem_cylinder_iff.mpr h)

lemma entropy_zero (a : ℕ → Bool)
    (hc : ∀ r : ℝ, 0 < r → ∃ L₀ : ℕ, ∀ L ≥ L₀, (blockCount a L : ℝ) ≤ Real.exp (r * L)) :
    @Dynamics.coverEntropy (orbitSet a) PseudoMetricSpace.toUniformSpace
      (shiftX a) Set.univ = 0 := by
  apply le_antisymm
  · unfold Dynamics.coverEntropy
    refine iSup₂_le fun U hU => ?_
    obtain ⟨ε, εpos, hε⟩ := Metric.mem_uniformity_dist.mp hU
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one εpos (by norm_num : (1 / 2 : ℝ) < 1)
    have key : ∀ n : ℕ, Dynamics.coverMincard (shiftX a) Set.univ U n
        ≤ (blockCount a (n + m) : ENat) := by
      intro n
      classical
      have hcov : Dynamics.IsDynCoverOf (shiftX a) Set.univ U n
          ((Finset.image (repPt a (n + m)) Finset.univ : Finset (orbitSet a)) :
            Set (orbitSet a)) := by
        intro y _
        have hy : y.1 ∈ closure (Set.range fun k => shiftB^[k] a) := y.2
        obtain ⟨z, ⟨k, rfl⟩, hz⟩ :=
          Metric.mem_closure_iff.mp hy ((1 / 2 : ℝ) ^ (n + m)) (by positivity)
        have hagree : ∀ i : Fin (n + m), a (k + i.val) = y.1 i := by
          intro i
          have h : y.1 i = (shiftB^[k] a) i := by
            first
              | exact PiNat.apply_eq_of_dist_lt hz (le_of_lt i.2)
              | exact (PiNat.mem_cylinder_iff_dist_le.mpr hz.le) i i.2
          rw [shiftB_iter_apply] at h
          rw [h, add_comm]
        obtain ⟨w, hw⟩ : ∃ w : Blk a (n + m), ∀ i : Fin (n + m), w.1 i = y.1 i :=
          ⟨⟨fun i => y.1 i, k, hagree⟩, fun i => rfl⟩
        have hag : ∀ j < n, ∀ i < m,
            ((shiftX a)^[j] (repPt a (n + m) w)).1 i = ((shiftX a)^[j] y).1 i := by
          intro j hj i hi
          rw [shiftX_iter_val, shiftX_iter_val, shiftB_iter_apply, shiftB_iter_apply,
            repPt_apply]
          have hij : i + j < n + m := by omega
          have hs := (Classical.choose_spec w.2 ⟨i + j, hij⟩).trans (hw ⟨i + j, hij⟩)
          rw [add_comm (i + j)]
          exact hs
        have hd1 : ∀ j < n,
            dist ((shiftX a)^[j] (repPt a (n + m) w)) ((shiftX a)^[j] y) < ε :=
          fun j hj => lt_of_le_of_lt (close_of_agree a (hag j hj)) hm
        have hmem : repPt a (n + m) w ∈
            ((Finset.image (repPt a (n + m)) Finset.univ : Finset (orbitSet a)) :
              Set (orbitSet a)) :=
          Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ w))
        have hP1 : (y, repPt a (n + m) w) ∈ Dynamics.dynEntourage (shiftX a) U n := by
          first
            | rw [Dynamics.mem_dynEntourage]
            | simp only [Dynamics.dynEntourage, Set.mem_iInter, Set.mem_preimage,
                Prod.map_apply]
          intro j hj
          apply hε
          rw [dist_comm]
          exact hd1 j hj
        have hP2 : (repPt a (n + m) w, y) ∈ Dynamics.dynEntourage (shiftX a) U n := by
          first
            | rw [Dynamics.mem_dynEntourage]
            | simp only [Dynamics.dynEntourage, Set.mem_iInter, Set.mem_preimage,
                Prod.map_apply]
          intro j hj
          apply hε
          exact hd1 j hj
        first
          | exact ⟨_, hmem, hP1⟩
          | exact ⟨_, hmem, hP2⟩
          | exact Set.mem_iUnion₂.mpr ⟨_, hmem, hP1⟩
          | exact Set.mem_iUnion₂.mpr ⟨_, hmem, hP2⟩
      have hle : (Finset.image (repPt a (n + m)) Finset.univ).card ≤ blockCount a (n + m) := by
        refine Finset.card_image_le.trans ?_
        rw [Finset.card_univ]
        first
          | exact Nat.card_eq_fintype_card.symm.le
          | exact (Nat.card_eq_fintype_card (α := Blk a (n + m))).symm.le
      calc Dynamics.coverMincard (shiftX a) Set.univ U n
          ≤ ((Finset.image (repPt a (n + m)) Finset.univ).card : ENat) :=
            hcov.coverMincard_le_card
        _ ≤ (blockCount a (n + m) : ENat) := by exact_mod_cast hle
    suffices hs : ∀ r : ℝ, 0 < r →
        Dynamics.coverEntropyEntourage (shiftX a) Set.univ U ≤ (r : EReal) by
      by_contra hcon
      obtain ⟨r, hr0, hrl⟩ := EReal.lt_iff_exists_real_btwn.mp (not_le.mp hcon)
      exact absurd (hs r (EReal.coe_pos.mp hr0)) (not_le.mpr hrl)
    intro r hr
    obtain ⟨L₀, hL₀⟩ := hc (r / 2) (by linarith)
    unfold Dynamics.coverEntropyEntourage
    refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [Filter.eventually_ge_atTop (L₀ + m + 1)] with n hn
    have hB : (blockCount a (n + m) : ℝ) ≤ Real.exp (r * n) := by
      refine (hL₀ (n + m) (by omega)).trans (Real.exp_le_exp.mpr ?_)
      have hmn : (m : ℝ) ≤ n := by exact_mod_cast (show m ≤ n by omega)
      push_cast
      nlinarith
    have h1 : ((Dynamics.coverMincard (shiftX a) Set.univ U n : ENat) : ENNReal)
        ≤ ENNReal.ofReal (Real.exp (r * n)) := by
      calc ((Dynamics.coverMincard (shiftX a) Set.univ U n : ENat) : ENNReal)
          ≤ ((blockCount a (n + m) : ENat) : ENNReal) := ENat.toENNReal_le.mpr (key n)
        _ = ENNReal.ofReal (blockCount a (n + m) : ℝ) := by simp
        _ ≤ ENNReal.ofReal (Real.exp (r * n)) := ENNReal.ofReal_le_ofReal hB
    have h2 : ENNReal.log ((Dynamics.coverMincard (shiftX a) Set.univ U n : ENat) : ENNReal)
        ≤ ((r * n : ℝ) : EReal) := by
      calc ENNReal.log ((Dynamics.coverMincard (shiftX a) Set.univ U n : ENat) : ENNReal)
          ≤ ENNReal.log (ENNReal.ofReal (Real.exp (r * n))) := by
            first
              | exact ENNReal.log_monotone h1
              | exact ENNReal.log_le_log_iff.mpr h1
              | exact ENNReal.log_le_log h1
        _ = ((r * n : ℝ) : EReal) := by
            first
              | rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp]
              | rw [ENNReal.log_ofReal, if_neg (not_le.mpr (Real.exp_pos _)), Real.log_exp]
    have hn1 : 0 < n := by omega
    have hncast : (n : EReal) = ((n : ℝ) : EReal) := by
      first | exact (EReal.coe_natCast).symm | rfl | norm_cast
    have hnpos : (0 : EReal) < n := by
      rw [hncast]; exact EReal.coe_pos.mpr (Nat.cast_pos.mpr hn1)
    have hntop : (n : EReal) ≠ ⊤ := by
      rw [hncast]; exact EReal.coe_ne_top _
    show ENNReal.log ((Dynamics.coverMincard (shiftX a) Set.univ U n : ENat) : ENNReal)
        / (n : EReal) ≤ (r : EReal)
    first
      | (rw [EReal.div_le_iff_le_mul hnpos hntop, hncast, ← EReal.coe_mul, mul_comm]; exact h2)
      | (rw [EReal.div_le_iff_le_mul hnpos hntop, hncast, ← EReal.coe_mul]; exact h2)
  · have hne : (Set.univ : Set (orbitSet a)).Nonempty := ⟨x0 a, Set.mem_univ _⟩
    letI instU : UniformSpace (orbitSet a) := PseudoMetricSpace.toUniformSpace
    first
      | exact Dynamics.coverEntropy_nonneg (shiftX a) hne
      | exact Dynamics.coverEntropy_nonneg hne
      | exact @Dynamics.coverEntropy_nonneg (orbitSet a) instU (shiftX a) Set.univ hne
      | exact @Dynamics.coverEntropy_nonneg (orbitSet a) instU (shiftX a) _ hne
      | exact @Dynamics.coverEntropy_nonneg (orbitSet a) instU _ (shiftX a) hne

theorem main : Hypothesis → Result := by
  intro H a hc
  unfold Hypothesis at H
  have hcpt : CompactSpace (orbitSet a) := isCompact_iff_compactSpace.mp (orbitSet_isCompact a)
  have hT : Continuous (shiftX a) :=
    (continuous_shiftB.comp continuous_subtype_val).subtype_mk (fun y => shiftB_mem a y.2)
  have hf : Continuous (fun y : orbitSet a => if y.1 0 = true then (1 : ℝ) else 0) :=
    (continuous_of_discreteTopology (f := fun b : Bool => if b = true then (1 : ℝ) else 0)).comp
      (continuous_eval0.comp continuous_subtype_val)
  have h := @H (orbitSet a) _ hcpt (shiftX a) hT (entropy_zero a hc)
    (fun y : orbitSet a => if y.1 0 = true then (1 : ℝ) else 0) hf (x0 a)
  refine Filter.Tendsto.congr (fun N => ?_) h
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [shiftX_iter_val, x0_val, shiftB_iter_apply, zero_add]
