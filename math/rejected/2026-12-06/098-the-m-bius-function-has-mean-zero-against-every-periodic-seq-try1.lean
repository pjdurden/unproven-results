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
open Filter Topology

/-- For every periodic real sequence `c` (period `q ≥ 1`), the Möbius function has
mean zero against `c`: `(1/N) ∑_{n<N} μ(n) c(n) → 0`. -/
def Result : Prop :=
  ∀ (c : ℕ → ℝ) (q : ℕ), 0 < q → (∀ n, c (n + q) = c n) →
    Tendsto
      (fun N : ℕ => (1 / (N : ℝ)) *
        ∑ n ∈ Finset.range N, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * c n)
      atTop (𝓝 0)

-- @@ Proof
open Filter Topology Uniformity

def wildRot (q : ℕ) (hq : 0 < q) (i : Fin q) : Fin q :=
  ⟨((i : ℕ) + 1) % q, Nat.mod_lt _ hq⟩

theorem wild_rot_iter (q : ℕ) (hq : 0 < q) (n : ℕ) :
    (((wildRot q hq)^[n] ⟨0, hq⟩ : Fin q) : ℕ) = n % q := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    show ((((wildRot q hq)^[n] ⟨0, hq⟩ : Fin q) : ℕ) + 1) % q = (n + 1) % q
    rw [ih]
    exact Nat.mod_add_mod n q 1

theorem wild_periodic_mod (c : ℕ → ℝ) (q : ℕ) (hc : ∀ n, c (n + q) = c n) (n : ℕ) :
    c (n % q) = c n := by
  have h : ∀ k m, c (m + q * k) = c m := by
    intro k
    induction k with
    | zero => intro m; simp
    | succ k ih =>
      intro m
      rw [mul_add_one, ← add_assoc, hc, ih]
  have := h (n / q) (n % q)
  rw [Nat.mod_add_div] at this
  exact this.symm

theorem wild_coverEntropy_finite {X : Type} [MetricSpace X] [Fintype X] [Nonempty X]
    (T : X → X) : Dynamics.coverEntropy T Set.univ = 0 := by
  have hTc : Continuous T := continuous_of_discreteTopology
  have hTu : UniformContinuous T := CompactSpace.uniformContinuous_of_continuous hTc
  have hcard : (0 : ℝ) < (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos
  have hL : ENNReal.log (((Fintype.card X : ℕ) : ℕ∞) : ENNReal)
      = ((Real.log (Fintype.card X : ℝ) : ℝ) : EReal) := by
    have e : (((Fintype.card X : ℕ) : ℕ∞) : ENNReal) = ENNReal.ofReal (Fintype.card X : ℝ) := by
      simp
    rw [e]
    exact ENNReal.log_ofReal_of_pos hcard
  have hE : ∀ U ∈ 𝓤 X, Dynamics.coverEntropyEntourage T Set.univ U ≤ 0 := by
    intro U hU
    have hbound : ∀ n : ℕ,
        Dynamics.coverMincard T Set.univ U n ≤ ((Fintype.card X : ℕ) : ℕ∞) := by
      intro n
      have hD := Dynamics.dynEntourage_mem_uniformity hTu hU n
      have hcov : Dynamics.IsDynCoverOf T Set.univ U n ((Finset.univ : Finset X) : Set X) := by
        unfold Dynamics.IsDynCoverOf
        intro y _
        have hyy : (y, y) ∈ Dynamics.dynEntourage T U n := refl_mem_uniformity hD
        simp
        exact ⟨y, hyy⟩
      have h1 : Dynamics.coverMincard T Set.univ U n
          ≤ ((Finset.univ : Finset X).card : ℕ∞) := by
        unfold Dynamics.coverMincard
        exact iInf₂_le Finset.univ hcov
      rw [Finset.card_univ] at h1
      exact h1
    have hlog : ∀ n : ℕ, ENNReal.log ((Dynamics.coverMincard T Set.univ U n : ℕ∞) : ENNReal)
        ≤ ((Real.log (Fintype.card X : ℝ) : ℝ) : EReal) := by
      intro n
      have h1 : ((Dynamics.coverMincard T Set.univ U n : ℕ∞) : ENNReal)
          ≤ (((Fintype.card X : ℕ) : ℕ∞) : ENNReal) :=
        ENat.toENNReal_le.mpr (hbound n)
      rw [← hL]
      exact ENNReal.log_monotone h1
    have hfg : ∀ n : ℕ,
        ENNReal.log ((Dynamics.coverMincard T Set.univ U n : ℕ∞) : ENNReal) / (n : EReal)
          ≤ (((Real.log (Fintype.card X : ℝ)) / (n : ℝ) : ℝ) : EReal) := by
      intro n
      have hn0 : (0 : EReal) ≤ (n : EReal) := Nat.cast_nonneg' n
      have step : ENNReal.log ((Dynamics.coverMincard T Set.univ U n : ℕ∞) : ENNReal) / (n : EReal)
          ≤ ((Real.log (Fintype.card X : ℝ) : ℝ) : EReal) / (n : EReal) :=
        EReal.div_le_div_right_of_nonneg hn0 (hlog n)
      have eq : ((Real.log (Fintype.card X : ℝ) : ℝ) : EReal) / (n : EReal)
          = (((Real.log (Fintype.card X : ℝ)) / (n : ℝ) : ℝ) : EReal) := by
        rw [EReal.coe_div]
        rfl
      rw [← eq]
      exact step
    have hg : Tendsto (fun n : ℕ => (((Real.log (Fintype.card X : ℝ)) / (n : ℝ) : ℝ) : EReal))
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ => (Real.log (Fintype.card X : ℝ)) / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_div_atTop_nhds_zero_nat _
      have h1 := (continuous_coe_real_ereal.tendsto 0).comp h0
      rw [EReal.coe_zero] at h1
      exact h1
    have hle : Dynamics.coverEntropyEntourage T Set.univ U
        ≤ Filter.limsup (fun n : ℕ => (((Real.log (Fintype.card X : ℝ)) / (n : ℝ) : ℝ) : EReal))
            atTop := by
      unfold Dynamics.coverEntropyEntourage
      exact Filter.limsup_le_limsup (Filter.Eventually.of_forall hfg)
    rw [hg.limsup_eq] at hle
    exact hle
  have hle : Dynamics.coverEntropy T Set.univ ≤ 0 := by
    unfold Dynamics.coverEntropy
    exact iSup₂_le hE
  exact le_antisymm hle (Dynamics.coverEntropy_nonneg T Set.univ_nonempty)

/-- A copy of `Fin q` carrying no topology except the one coming from the metric below. -/
def WildCyc (q : ℕ) : Type := Fin q

instance wildCycFintype (q : ℕ) : Fintype (WildCyc q) :=
  inferInstanceAs (Fintype (Fin q))

instance wildCycMetric (q : ℕ) : MetricSpace (WildCyc q) :=
  MetricSpace.induced (fun i : WildCyc q => ((Fin.val (show Fin q from i) : ℕ) : ℝ))
    (by
      intro a b h
      exact Fin.ext (Nat.cast_injective h))
    inferInstance

theorem main : Hypothesis → Result := by
  intro H
  unfold Hypothesis at H
  unfold Result
  intro c q hq hc
  haveI : Nonempty (WildCyc q) := ⟨show WildCyc q from (⟨0, hq⟩ : Fin q)⟩
  let T : WildCyc q → WildCyc q := fun i => show WildCyc q from wildRot q hq (show Fin q from i)
  let f : WildCyc q → ℝ := fun i => c (Fin.val (show Fin q from i))
  have key := H (WildCyc q) T continuous_of_discreteTopology
    (wild_coverEntropy_finite T)
    f continuous_of_discreteTopology (show WildCyc q from (⟨0, hq⟩ : Fin q))
  refine key.congr (fun N => ?_)
  congr 1
  refine Finset.sum_congr rfl (fun n _ => ?_)
  show ((ArithmeticFunction.moebius n : ℤ) : ℝ) * c (((wildRot q hq)^[n] ⟨0, hq⟩ : Fin q) : ℕ)
    = ((ArithmeticFunction.moebius n : ℤ) : ℝ) * c n
  rw [wild_rot_iter, wild_periodic_mod c q hc]
