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

def Result : Prop :=
  ∀ (q : ℕ) (c : ℕ → ℝ), 0 < q → Function.Periodic c q →
    Tendsto
      (fun N : ℕ => (1 / (N : ℝ)) *
        ∑ n ∈ range N, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * c n)
      atTop (𝓝 0)

-- @@ Proof
open Filter Topology Finset

lemma entEnt_singleton {X : Type*} [UniformSpace X] (T : X → X) (x : X) (U : SetRel X X)
    (hU : U ∈ uniformity X) : Dynamics.coverEntropyEntourage T {x} U = 0 := by
  have hmem : ∀ (z : X) (n : ℕ), (z, z) ∈ Dynamics.dynEntourage T U n := by
    intro z n
    first
    | exact Dynamics.mem_dynEntourage.2 (fun k _ => refl_mem_uniformity hU)
    | (simp only [Dynamics.dynEntourage, Set.mem_iInter, Set.mem_preimage, Prod.map_apply]; intro k _; exact refl_mem_uniformity hU)
    | simp [Dynamics.dynEntourage, refl_mem_uniformity hU]
  have h1 : ∀ n : ℕ, Dynamics.coverMincard T {x} U n = 1 := by
    intro n
    have hcov : Dynamics.IsDynCoverOf T {x} U n (((({x} : Finset X)) : Set X)) := by
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      rw [hy]
      first
      | exact ⟨x, Finset.mem_coe.2 (Finset.mem_singleton_self x), hmem x n⟩
      | exact Set.mem_biUnion (x := x) (Finset.mem_coe.2 (Finset.mem_singleton_self x)) (hmem x n)
      | (simp only [Finset.coe_singleton, Set.mem_singleton_iff, exists_eq_left,
          Set.biUnion_singleton, UniformSpace.ball, Set.mem_preimage]; exact hmem x n)
    have hle : Dynamics.coverMincard T {x} U n ≤ 1 := by
      simpa using hcov.coverMincard_le_card
    have hne : Dynamics.coverMincard T {x} U n ≠ 0 := fun h =>
      Set.singleton_ne_empty x ((Dynamics.coverMincard_eq_zero_iff T {x} U n).1 h)
    have hge : 1 ≤ Dynamics.coverMincard T {x} U n := by
      first
      | exact Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 hne)
      | exact ENat.one_le_iff_ne_zero.2 hne
    exact le_antisymm hle hge
  unfold Dynamics.coverEntropyEntourage
  simp only [h1]
  first
  | simp [ExpGrowth.expGrowthSup, ENNReal.log_one, EReal.zero_div, Filter.limsup_const]
  | (unfold ExpGrowth.expGrowthSup; simp)
  | exact ExpGrowth.expGrowthSup_const one_ne_zero ENNReal.one_ne_top
  | simp [ExpGrowth.expGrowthSup]

lemma ent_singleton_le {X : Type*} [UniformSpace X] (T : X → X) (x : X) :
    Dynamics.coverEntropy T {x} ≤ 0 := by
  unfold Dynamics.coverEntropy
  refine iSup₂_le (fun U hU => ?_)
  rw [entEnt_singleton T x U hU]

lemma ent_finset_le {X : Type*} [UniformSpace X] (T : X → X) (s : Finset X) :
    Dynamics.coverEntropy T (s : Set X) ≤ 0 := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp [Dynamics.coverEntropy_empty]
  · intro a s _ ih
    rw [Finset.coe_insert, Set.insert_eq, Dynamics.coverEntropy_union]
    exact max_le (ent_singleton_le T a) ih

lemma entropy_finite_zero {X : Type*} [UniformSpace X] [Finite X] (T : X → X)
    (hne : (Set.univ : Set X).Nonempty) : Dynamics.coverEntropy T Set.univ = 0 := by
  classical
  have : Fintype X := Fintype.ofFinite X
  refine le_antisymm ?_ (Dynamics.coverEntropy_nonneg T hne)
  have h := ent_finset_le T (Finset.univ : Finset X)
  rwa [Finset.coe_univ] at h

def Cyc (p : ℕ) : Type := Fin (p + 1)

instance (p : ℕ) : MetricSpace (Cyc p) :=
  MetricSpace.induced (fun i : Cyc p => ((Fin.val (i : Fin (p + 1)) : ℕ) : ℝ))
    (fun a b h => Fin.ext (by simpa using h)) inferInstance

instance (p : ℕ) : Finite (Cyc p) := inferInstanceAs (Finite (Fin (p + 1)))

def cycStep (p : ℕ) (i : Cyc p) : Cyc p :=
  (⟨(Fin.val (i : Fin (p + 1)) + 1) % (p + 1), Nat.mod_lt _ (Nat.succ_pos p)⟩ : Fin (p + 1))

def cycZero (p : ℕ) : Cyc p := (0 : Fin (p + 1))

lemma cycStep_val (p : ℕ) (i : Cyc p) :
    Fin.val (cycStep p i : Fin (p + 1)) = (Fin.val (i : Fin (p + 1)) + 1) % (p + 1) := rfl

lemma iter_val (p n : ℕ) :
    Fin.val ((cycStep p)^[n] (cycZero p) : Fin (p + 1)) = n % (p + 1) := by
  induction n with
  | zero =>
    show Fin.val (0 : Fin (p + 1)) = 0 % (p + 1)
    simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', cycStep_val, ih]
    rw [Nat.add_mod (n % (p + 1)) 1 (p + 1), Nat.mod_mod, ← Nat.add_mod]

lemma periodic_mod {c : ℕ → ℝ} {m : ℕ} (hc : Function.Periodic c m) (n : ℕ) :
    c (n % m) = c n := by
  have key : ∀ k r : ℕ, c (r + m * k) = c r := by
    intro k
    induction k with
    | zero => intro r; simp
    | succ k ih =>
      intro r
      rw [Nat.mul_succ, ← Nat.add_assoc]
      exact (hc (r + m * k)).trans (ih r)
  have h := key (n / m) (n % m)
  rw [Nat.mod_add_div] at h
  exact h.symm

theorem main : Hypothesis → Result := by
  intro hyp q c hq hc
  cases q with
  | zero => exact absurd hq (lt_irrefl 0)
  | succ p =>
    have hT : Continuous (cycStep p) := continuous_of_discreteTopology
    have hE : Dynamics.coverEntropy (cycStep p) Set.univ = 0 :=
      entropy_finite_zero _ ⟨cycZero p, Set.mem_univ _⟩
    have hf : Continuous (fun i : Cyc p => c (Fin.val (i : Fin (p + 1)))) :=
      continuous_of_discreteTopology
    have h := hyp (Cyc p) (cycStep p) hT hE (fun i : Cyc p => c (Fin.val (i : Fin (p + 1))))
      hf (cycZero p)
    refine Filter.Tendsto.congr (fun N => ?_) h
    show (1 / (N : ℝ)) * _ = (1 / (N : ℝ)) * _
    congr 1
    refine Finset.sum_congr rfl (fun n _ => ?_)
    simp only [iter_val, periodic_mod hc]
