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

/-- The Möbius function has mean zero along every residue class modulo every `q ≥ 1`. -/
def Result : Prop :=
  ∀ q a : ℕ, 0 < q →
    Tendsto (fun N : ℕ => (1 / (N : ℝ)) *
      ∑ n ∈ (range N).filter (fun n => n % q = a), ((ArithmeticFunction.moebius n : ℤ) : ℝ))
      atTop (𝓝 0)

-- @@ Proof
open Filter Topology Finset Dynamics

lemma ereal_div_nat_tendsto (r : ℝ) :
    Tendsto (fun n : ℕ => (r : EReal) / (n : EReal)) atTop (𝓝 0) := by
  have hreal : Tendsto (fun n : ℕ => r / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat r
  have h3 : Tendsto (fun n : ℕ => ((r / (n : ℝ) : ℝ) : EReal)) atTop
      (𝓝 ((0 : ℝ) : EReal)) := by
    first
    | exact (EReal.continuous_coe_real_ereal.tendsto _).comp hreal
    | exact EReal.tendsto_coe.2 hreal
  rw [EReal.coe_zero] at h3
  refine h3.congr (fun n => ?_)
  have e1 : ((n : ℝ) : EReal) = (n : EReal) := by
    first | rfl | simp
  rw [← e1]
  first | rfl | exact EReal.coe_div r n

lemma coverEntropy_finite_eq_zero {X : Type} [MetricSpace X] [Finite X] [Nonempty X]
    (T : X → X) : coverEntropy T Set.univ = 0 := by
  classical
  cases nonempty_fintype X
  have hc : Fintype.card X ≠ 0 := Fintype.card_ne_zero
  obtain ⟨L, hL⟩ : ∃ L : EReal, L = ENNReal.log (((Fintype.card X : ℕ∞)) : ENNReal) :=
    ⟨_, rfl⟩
  have hTop : L ≠ ⊤ := by
    rw [hL]
    first
    | (rw [Ne, ENNReal.log_eq_top_iff]; simp)
    | simp [ENNReal.log_eq_top_iff]
  have hBot : L ≠ ⊥ := by
    rw [hL]
    first
    | (rw [Ne, ENNReal.log_eq_bot_iff]; simp [hc])
    | simp [ENNReal.log_eq_bot_iff, hc]
  have hrL : ((L.toReal : ℝ) : EReal) = L := EReal.coe_toReal hTop hBot
  have hlim := ereal_div_nat_tendsto L.toReal
  rw [hrL] at hlim
  refine le_antisymm ?_ (coverEntropy_nonneg T Set.univ_nonempty)
  first
  | refine iSup₂_le (fun U hU => ?_)
  | (unfold coverEntropy; refine iSup₂_le (fun U hU => ?_))
  have hpt : ∀ n : ℕ, ENNReal.log ((coverMincard T Set.univ U n : ℕ∞) : ENNReal) / (n : EReal)
      ≤ L / (n : EReal) := by
    intro n
    have hy : ∀ y : X, (y, y) ∈ dynEntourage T U n := by
      intro y
      first
      | exact mem_dynEntourage.2 (fun k _ => refl_mem_uniformity hU)
      | (simp only [dynEntourage, Set.mem_iInter, Set.mem_preimage, Prod.map_apply];
          exact fun k _ => refl_mem_uniformity hU)
      | (simp [dynEntourage]; intro k _; exact refl_mem_uniformity hU)
    have hcov : IsDynCoverOf T Set.univ U n ((Finset.univ : Finset X) : Set X) := by
      intro y _
      first
      | exact Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_univ y)) (hy y)
      | exact Set.mem_biUnion (x := y) (by simp) (hy y)
      | exact ⟨y, Finset.mem_coe.2 (Finset.mem_univ y), hy y⟩
      | exact ⟨y, Finset.mem_univ y, hy y⟩
      | exact ⟨y, Set.mem_univ y, hy y⟩
      | (refine ⟨y, by simp, ?_⟩; simpa [UniformSpace.ball] using hy y)
      | (simp only [Set.mem_iUnion]; exact ⟨y, Finset.mem_univ y, hy y⟩)
      | (simp [UniformSpace.ball]; exact ⟨y, hy y⟩)
      | (simp; exact ⟨y, hy y⟩)
    have hle : coverMincard T Set.univ U n ≤ (Fintype.card X : ℕ∞) := by
      have h0 := hcov.coverMincard_le_card
      rwa [Finset.card_univ] at h0
    have hle' : ((coverMincard T Set.univ U n : ℕ∞) : ENNReal)
        ≤ ((Fintype.card X : ℕ∞) : ENNReal) := by
      first
      | exact ENat.toENNReal_le.2 hle
      | exact ENat.toENNReal_mono hle
      | exact_mod_cast hle
    have hlog : ENNReal.log ((coverMincard T Set.univ U n : ℕ∞) : ENNReal) ≤ L := by
      rw [hL]
      first
      | exact ENNReal.log_monotone hle'
      | exact ENNReal.log_le_log_iff.2 hle'
      | exact ENNReal.log_strictMono.monotone hle'
    have hn : (0 : EReal) ≤ (n : EReal) := by
      first
      | exact Nat.cast_nonneg' n
      | positivity
      | exact_mod_cast Nat.zero_le n
      | simp
    first
    | exact EReal.div_le_div_right_of_nonneg hn hlog
    | exact EReal.monotone_div_right_of_nonneg hn hlog
    | gcongr
  have hstep : coverEntropyEntourage T Set.univ U
      ≤ atTop.limsup (fun n : ℕ => L / (n : EReal)) := by
    first
    | exact limsup_le_limsup (Filter.Eventually.of_forall hpt)
    | (unfold coverEntropyEntourage; exact limsup_le_limsup (Filter.Eventually.of_forall hpt))
  exact hstep.trans (le_of_eq hlim.limsup_eq)

abbrev S (q : ℕ) : Type := {n : ℕ // n < q}

def rot (q : ℕ) (hq : 0 < q) : S q → S q := fun x => ⟨(x.1 + 1) % q, Nat.mod_lt _ hq⟩

def ind (q a : ℕ) : S q → ℝ := fun x => if x.1 = a then 1 else 0

lemma finite_S (q : ℕ) : Finite (S q) :=
  Finite.of_injective (fun x : S q => (⟨x.1, x.2⟩ : Fin q))
    (fun _ _ h => Subtype.ext (congrArg Fin.val h))

lemma rot_continuous (q : ℕ) (hq : 0 < q) : Continuous (rot q hq) :=
  continuous_of_discreteTopology

lemma ind_continuous (q a : ℕ) : Continuous (ind q a) :=
  continuous_of_discreteTopology

lemma iter_rot (q : ℕ) (hq : 0 < q) (n : ℕ) :
    (rot q hq)^[n] ⟨0, hq⟩ = ⟨n % q, Nat.mod_lt n hq⟩ := by
  induction n with
  | zero => exact Subtype.ext (by simp)
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    apply Subtype.ext
    show (k % q + 1) % q = (k + 1) % q
    exact Nat.mod_add_mod k q 1

theorem main : Hypothesis → Result := by
  intro H
  unfold Hypothesis at H
  intro q a hq
  have : Finite (S q) := finite_S q
  have : Nonempty (S q) := ⟨⟨0, hq⟩⟩
  have : CompactSpace (S q) := Finite.compactSpace
  have hent : Dynamics.coverEntropy (rot q hq) Set.univ = 0 :=
    coverEntropy_finite_eq_zero (rot q hq)
  have h := H (S q) (rot q hq) (rot_continuous q hq) hent (ind q a) (ind_continuous q a) ⟨0, hq⟩
  refine h.congr (fun N => ?_)
  congr 1
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [iter_rot q hq n]
  first
  | simp [ind]
  | (simp only [ind]; split_ifs <;> simp_all)
