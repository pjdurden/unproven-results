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
  ∀ q : ℕ, 0 < q → ∀ c : ℕ → ℝ, (∀ n, c (n + q) = c n) →
    Tendsto
      (fun N : ℕ => (1 / (N : ℝ)) *
        ∑ n ∈ range N, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * c n)
      atTop (𝓝 0)

-- @@ Proof
open Filter Topology Finset

lemma diag_mem_dynEntourage {X : Type*} [UniformSpace X] (T : X → X) {U : SetRel X X}
    (hU : U ∈ uniformity X) (n : ℕ) (y : X) : (y, y) ∈ Dynamics.dynEntourage T U n := by
  exact Dynamics.mem_dynEntourage.2 (fun k _ => refl_mem_uniformity hU)

lemma coverMincard_singleton_eq_one {X : Type*} [UniformSpace X] (T : X → X) (x : X)
    {U : SetRel X X} (hU : U ∈ uniformity X) (n : ℕ) :
    Dynamics.coverMincard T {x} U n = 1 := by
  apply le_antisymm
  · have hc : Dynamics.IsDynCoverOf T {x} U n (({x} : Finset X) : Set X) := by
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      rw [hy]
      first
      | exact ⟨x, by simp, diag_mem_dynEntourage T hU n x⟩
      | exact Set.mem_iUnion₂.2 ⟨x, by simp, diag_mem_dynEntourage T hU n x⟩
      | exact Set.mem_iUnion₂.2 ⟨x, by simp, by
          simpa [UniformSpace.ball] using diag_mem_dynEntourage T hU n x⟩
    have h1 := hc.coverMincard_le_card
    simpa using h1
  · unfold Dynamics.coverMincard
    refine le_iInf₂ fun s hs => ?_
    obtain ⟨y, hy, -⟩ := hs (Set.mem_singleton x)
    have hpos : 1 ≤ s.card := Finset.one_le_card.2 ⟨y, Finset.mem_coe.1 hy⟩
    exact_mod_cast hpos

lemma coverEntropyEntourage_singleton {X : Type*} [UniformSpace X] (T : X → X) (x : X)
    {U : SetRel X X} (hU : U ∈ uniformity X) :
    Dynamics.coverEntropyEntourage T {x} U = 0 := by
  simp [Dynamics.coverEntropyEntourage, coverMincard_singleton_eq_one T x hU]
  first
  | simp [ExpGrowth.expGrowthSup]
  | (rw [ExpGrowth.expGrowthSup]
     simp only [ENNReal.log_one, zero_div]
     exact Filter.limsup_const 0)
  | (unfold ExpGrowth.expGrowthSup
     simp [ENNReal.log_one, Filter.limsup_const])

lemma coverEntropy_singleton {X : Type*} [UniformSpace X] (T : X → X) (x : X) :
    Dynamics.coverEntropy T {x} = 0 := by
  apply le_antisymm
  · unfold Dynamics.coverEntropy
    exact iSup₂_le fun U hU => (coverEntropyEntourage_singleton T x hU).le
  · exact Dynamics.coverEntropy_nonneg T (Set.singleton_nonempty x)

theorem coverEntropy_univ_of_finite {X : Type*} [UniformSpace X] [Finite X] [Nonempty X]
    (T : X → X) : Dynamics.coverEntropy T Set.univ = 0 := by
  have h := Dynamics.coverEntropy_iUnion_of_finite (T := T) (F := fun y : X => ({y} : Set X))
  simp only [Set.iUnion_of_singleton] at h
  rw [h]
  simp [coverEntropy_singleton]

lemma periodic_mod (c : ℕ → ℝ) (q : ℕ) (hc : ∀ n, c (n + q) = c n) (n : ℕ) :
    c (n % q) = c n := by
  have key : ∀ k m, c (m + q * k) = c m := by
    intro k
    induction k with
    | zero => intro m; simp
    | succ k ih => intro m; rw [mul_add, mul_one, ← add_assoc, hc, ih]
  conv_rhs => rw [← Nat.mod_add_div n q]
  rw [key]

abbrev Cyc (q : ℕ) : Type := ↥(Set.Iio q)

def cycStep (q : ℕ) (hq : 0 < q) (x : Cyc q) : Cyc q :=
  ⟨(x.1 + 1) % q, Set.mem_Iio.2 (Nat.mod_lt _ hq)⟩

lemma cycStep_iterate (q : ℕ) (hq : 0 < q) (n : ℕ) :
    ((cycStep q hq)^[n] (⟨0, Set.mem_Iio.2 hq⟩ : Cyc q)).1 = n % q := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    show (((cycStep q hq)^[n] (⟨0, Set.mem_Iio.2 hq⟩ : Cyc q)).1 + 1) % q = (n + 1) % q
    rw [ih, Nat.mod_add_mod]

theorem main : Hypothesis → Result := by
  intro h q hq c hc
  have : Finite (Cyc q) := (Set.finite_Iio q).to_subtype
  have : Nonempty (Cyc q) := ⟨⟨0, Set.mem_Iio.2 hq⟩⟩
  have hT : Continuous (cycStep q hq) := continuous_of_discreteTopology
  have hf : Continuous (fun x : Cyc q => c x.1) := continuous_of_discreteTopology
  have key := h (Cyc q) (cycStep q hq) hT (coverEntropy_univ_of_finite _)
    (fun x : Cyc q => c x.1) hf ⟨0, Set.mem_Iio.2 hq⟩
  have hfc : ∀ n : ℕ, c ((cycStep q hq)^[n] (⟨0, Set.mem_Iio.2 hq⟩ : Cyc q)).1 = c n := by
    intro n
    rw [cycStep_iterate, periodic_mod c q hc n]
  simpa only [hfc] using key
