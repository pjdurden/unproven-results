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
  ∀ (q : ℕ) (a : ℕ → ℝ), 0 < q → (∀ n, a (n + q) = a n) →
    Tendsto
      (fun N : ℕ => (1 / (N : ℝ)) *
        ∑ n ∈ range N, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * a n)
      atTop (𝓝 0)

-- @@ Proof
open Filter Topology Finset

theorem coverEntropy_finite_eq_zero {X : Type} [MetricSpace X] [Fintype X] [Nonempty X]
    (T : X → X) : Dynamics.coverEntropy T Set.univ = 0 := by
  refine le_antisymm ?_ (Dynamics.coverEntropy_nonneg T Set.univ_nonempty)
  unfold Dynamics.coverEntropy
  refine iSup₂_le fun U hU => ?_
  have hcov : ∀ n : ℕ, Dynamics.coverMincard T Set.univ U n ≤ (Fintype.card X : ℕ∞) := by
    intro n
    rw [← Finset.card_univ]
    apply Dynamics.IsDynCoverOf.coverMincard_le_card
    unfold Dynamics.IsDynCoverOf
    intro y _
    have hy : (y, y) ∈ Dynamics.dynEntourage T U n :=
      Dynamics.mem_dynEntourage.2 fun k _ => refl_mem_uniformity hU
    first
    | exact ⟨y, by simp, hy⟩
    | exact Set.mem_iUnion₂.2 ⟨y, Finset.mem_univ y, hy⟩
  have hKpos : 0 < Fintype.card X := Fintype.card_pos
  have hlim : Tendsto (fun n : ℕ => ENNReal.log (Fintype.card X : ENNReal) / (n : EReal))
      atTop (𝓝 0) := by
    apply EReal.tendsto_const_div_atTop_nhds_zero_nat
    · first
      | (rw [Ne, ENNReal.log_eq_bot_iff]; exact_mod_cast hKpos.ne')
      | simp [ENNReal.log_eq_bot_iff, hKpos.ne']
      | simp
    · first
      | (rw [Ne, ENNReal.log_eq_top_iff]; exact ENNReal.natCast_ne_top _)
      | simp [ENNReal.log_eq_top_iff]
      | simp
  unfold Dynamics.coverEntropyEntourage
  calc _ ≤ atTop.limsup
        (fun n : ℕ => ENNReal.log (Fintype.card X : ENNReal) / (n : EReal)) := by
        refine Filter.limsup_le_limsup (Filter.Eventually.of_forall fun n => ?_)
        have hlog : ENNReal.log ((Dynamics.coverMincard T Set.univ U n : ℕ∞) : ENNReal)
            ≤ ENNReal.log (Fintype.card X : ENNReal) := by
          apply ENNReal.log_monotone
          first
          | exact_mod_cast hcov n
          | (have h2 := ENat.toENNReal_le.2 (hcov n); simpa using h2)
        have hn : (0 : EReal) ≤ (n : EReal) := by
          first
          | exact Nat.cast_nonneg' n
          | exact Nat.cast_nonneg n
          | positivity
          | exact_mod_cast Nat.zero_le n
          | simp
        first
        | exact EReal.div_le_div_right_of_nonneg hn hlog
        | exact EReal.monotone_div_right_of_nonneg hn hlog
    _ = 0 := hlim.limsup_eq

/-- A copy of `Fin q` carrying no inherited topology. -/
def Cyc (q : ℕ) : Type := Fin q

instance instMetricCyc (q : ℕ) : MetricSpace (Cyc q) :=
  MetricSpace.induced (fun i : Fin q => ((i.val : ℕ) : ℝ))
    (Nat.cast_injective.comp Fin.val_injective) inferInstance

instance instFintypeCyc (q : ℕ) : Fintype (Cyc q) := inferInstanceAs (Fintype (Fin q))

def c0 (q : ℕ) (hq : 0 < q) : Cyc q := (⟨0, hq⟩ : Fin q)

def rot (q : ℕ) (hq : 0 < q) : Cyc q → Cyc q :=
  fun i => (⟨(Fin.val (i : Fin q) + 1) % q, Nat.mod_lt _ hq⟩ : Fin q)

theorem rot_iterate (q : ℕ) (hq : 0 < q) (n : ℕ) :
    Fin.val (((rot q hq)^[n] (c0 q hq)) : Fin q) = n % q := by
  induction n with
  | zero =>
    show (0 : ℕ) = 0 % q
    rw [Nat.zero_mod]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    show (Fin.val (((rot q hq)^[n] (c0 q hq)) : Fin q) + 1) % q = (n + 1) % q
    rw [ih, Nat.mod_add_mod]

theorem main : Hypothesis → Result := by
  intro h q a hq ha
  have hne : Nonempty (Cyc q) := ⟨c0 q hq⟩
  have hdisc : DiscreteTopology (Cyc q) := by
    first
    | exact Finite.instDiscreteTopology
    | infer_instance
  have hT : Continuous (rot q hq) := continuous_of_discreteTopology
  have hf : Continuous (fun i : Cyc q => a (Fin.val (i : Fin q))) :=
    continuous_of_discreteTopology
  have key := h (Cyc q) (rot q hq) hT (coverEntropy_finite_eq_zero (rot q hq))
    (fun i : Cyc q => a (Fin.val (i : Fin q))) hf (c0 q hq)
  have hper : ∀ m k : ℕ, a (m + q * k) = a m := by
    intro m k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_add, Nat.mul_one, ← Nat.add_assoc, ha, ih]
  have hmod : ∀ n : ℕ, a (n % q) = a n := by
    intro n
    conv_rhs => rw [← Nat.mod_add_div n q]
    exact (hper _ _).symm
  refine Filter.Tendsto.congr (fun N => ?_) key
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  congr 1
  show a (Fin.val (((rot q hq)^[n] (c0 q hq)) : Fin q)) = a n
  rw [rot_iterate q hq n, hmod]
