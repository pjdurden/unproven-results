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

/-- The Möbius function has mean zero against every periodic real sequence. -/
def Result : Prop :=
  ∀ (q : ℕ), 0 < q → ∀ a : ℕ → ℝ, Function.Periodic a q →
    Tendsto (fun N : ℕ => (1 / (N : ℝ)) *
      ∑ n ∈ range N, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * a n) atTop (𝓝 0)

-- @@ Proof
open Filter Topology Finset

lemma entropy_zero {X : Type} [MetricSpace X] [Fintype X] [Nonempty X] (T : X → X) :
    Dynamics.coverEntropy T Set.univ = 0 := by
  refine le_antisymm ?_ ?_
  · unfold Dynamics.coverEntropy
    refine iSup₂_le fun U hU => ?_
    have hcov : ∀ n : ℕ, Dynamics.coverMincard T Set.univ U n ≤ ((Fintype.card X : ℕ) : ENat) := by
      intro n
      have hd : ∀ y : X, (y, y) ∈ Dynamics.dynEntourage T U n := by
        intro y
        first
        | (simp only [Dynamics.dynEntourage, Set.mem_iInter, Set.mem_preimage, Prod.map_apply]
           intros
           exact refl_mem_uniformity hU)
        | (unfold Dynamics.dynEntourage
           simp only [Set.mem_iInter]
           intros
           exact refl_mem_uniformity hU)
        | simp [Dynamics.dynEntourage, refl_mem_uniformity hU]
      have hc : Dynamics.IsDynCoverOf T Set.univ U n ((Finset.univ : Finset X) : Set X) := by
        intro y _
        first
        | exact ⟨y, Finset.mem_coe.2 (Finset.mem_univ _), hd y⟩
        | exact Set.mem_iUnion₂.mpr ⟨y, Finset.mem_coe.2 (Finset.mem_univ _), hd y⟩
        | simp [hd]
      have h1 : Dynamics.coverMincard T Set.univ U n ≤ ((Finset.univ : Finset X).card : ENat) := by
        first
        | exact hc.coverMincard_le_card
        | exact iInf₂_le (Finset.univ : Finset X) hc
        | (unfold Dynamics.coverMincard; exact iInf₂_le _ hc)
      first
      | (rw [Finset.card_univ] at h1; exact h1)
      | simpa [Finset.card_univ] using h1
    have hn0 : ∀ n : ℕ, (0 : EReal) ≤ (n : EReal) := by
      intro n
      first
      | exact Nat.cast_nonneg' n
      | exact Nat.cast_nonneg n
      | positivity
      | exact_mod_cast Nat.zero_le n
      | simp
    have hc_top : ENNReal.log (ENat.toENNReal ((Fintype.card X : ℕ) : ENat)) ≠ ⊤ := by
      first
      | (rw [Ne, ENNReal.log_eq_top_iff]; simp)
      | simp
    have hc_bot : ENNReal.log (ENat.toENNReal ((Fintype.card X : ℕ) : ENat)) ≠ ⊥ := by
      first
      | (rw [Ne, ENNReal.log_eq_bot_iff]; simp [Fintype.card_ne_zero])
      | simp [Fintype.card_ne_zero]
    have htend : Tendsto (fun n : ℕ =>
        ENNReal.log (ENat.toENNReal ((Fintype.card X : ℕ) : ENat)) / (n : EReal)) atTop (𝓝 0) :=
      EReal.tendsto_const_div_atTop_nhds_zero_nat hc_bot hc_top
    unfold Dynamics.coverEntropyEntourage
    refine le_trans (Filter.limsup_le_limsup (Filter.Eventually.of_forall fun n => ?_))
      (le_of_eq htend.limsup_eq)
    have hle : ENat.toENNReal (Dynamics.coverMincard T Set.univ U n)
        ≤ ENat.toENNReal ((Fintype.card X : ℕ) : ENat) := by
      first
      | exact ENat.toENNReal_le.mpr (hcov n)
      | exact ENat.toENNReal_mono (hcov n)
      | exact_mod_cast hcov n
    have hlog : ENNReal.log (ENat.toENNReal (Dynamics.coverMincard T Set.univ U n))
        ≤ ENNReal.log (ENat.toENNReal ((Fintype.card X : ℕ) : ENat)) := by
      first
      | exact ENNReal.log_monotone hle
      | exact ENNReal.log_le_log hle
      | exact ENNReal.log_le_log_iff.mpr hle
    first
    | exact EReal.div_le_div_right_of_nonneg (hn0 n) hlog
    | exact EReal.monotone_div_right_of_nonneg (hn0 n) hlog
    | (dsimp only; exact EReal.div_le_div_right_of_nonneg (hn0 n) hlog)
    | (dsimp only; gcongr)
  · first
    | exact Dynamics.coverEntropy_nonneg T Set.univ_nonempty
    | exact Dynamics.coverEntropy_nonneg T (Set.univ_nonempty (α := X))

/-- The cyclic group of order `m+1`, as a finite metric space. -/
def Cyc (m : ℕ) : Type := Fin (m + 1)

def toFin (m : ℕ) (i : Cyc m) : Fin (m + 1) := i

def ofFin (m : ℕ) (i : Fin (m + 1)) : Cyc m := i

instance Cyc.instFintype (m : ℕ) : Fintype (Cyc m) := inferInstanceAs (Fintype (Fin (m + 1)))

instance Cyc.instNonempty (m : ℕ) : Nonempty (Cyc m) := ⟨ofFin m 0⟩

def cval (m : ℕ) (i : Cyc m) : ℕ := (toFin m i).val

lemma cval_injective (m : ℕ) : Function.Injective (cval m) := by
  intro i j h
  exact Fin.val_injective h

instance Cyc.instMetricSpace (m : ℕ) : MetricSpace (Cyc m) :=
  MetricSpace.induced (cval m) (cval_injective m) inferInstance

def rot (m : ℕ) : Cyc m → Cyc m := fun i => ofFin m (toFin m i + 1)

def c0 (m : ℕ) : Cyc m := ofFin m 0

lemma rot_iter (m n : ℕ) : cval m ((rot m)^[n] (c0 m)) = n % (m + 1) := by
  induction n with
  | zero =>
    show Fin.val (0 : Fin (m + 1)) = 0 % (m + 1)
    simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have ih' : (toFin m ((rot m)^[k] (c0 m))).val = k % (m + 1) := ih
    show (toFin m ((rot m)^[k] (c0 m)) + 1 : Fin (m + 1)).val = (k + 1) % (m + 1)
    have h1 : Fin.val (1 : Fin (m + 1)) = 1 % (m + 1) := by
      first
      | rfl
      | exact Fin.val_one' (m + 1)
      | simp
    rw [Fin.val_add, ih', h1]
    first
    | exact (Nat.add_mod _ _ _).symm
    | rw [Nat.add_mod_mod, Nat.mod_add_mod]
    | simp [Nat.add_mod]

lemma periodic_mod (a : ℕ → ℝ) (q : ℕ) (ha : Function.Periodic a q) (n : ℕ) :
    a (n % q) = a n := by
  have hk : ∀ k r : ℕ, a (r + q * k) = a r := by
    intro k
    induction k with
    | zero => intro r; simp
    | succ k ih =>
      intro r
      have e : r + q * (k + 1) = (r + q * k) + q := by ring
      rw [e, ha (r + q * k), ih]
  have := hk (n / q) (n % q)
  rw [Nat.mod_add_div] at this
  exact this.symm

theorem main : Hypothesis → Result := by
  intro h q hq a ha
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  have : DiscreteTopology (Cyc m) := Finite.instDiscreteTopology
  have hT : Continuous (rot m) := continuous_of_discreteTopology
  have hf : Continuous (fun i : Cyc m => a (cval m i)) := continuous_of_discreteTopology
  have key := h (Cyc m) (rot m) hT (entropy_zero (rot m))
    (fun i : Cyc m => a (cval m i)) hf (c0 m)
  refine Filter.Tendsto.congr (fun N => ?_) key
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  show _ * a (cval m ((rot m)^[n] (c0 m))) = _
  rw [rot_iter, periodic_mod a (m + 1) ha]
