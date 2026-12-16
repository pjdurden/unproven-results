-- @@ Hyp
/-- The Euclidean plane, where Smale's sixth problem is posed. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Center of mass of the point masses `m i` placed at `x i`. -/
def centerOfMass {n : ℕ} (m : Fin n → ℝ) (x : Fin n → Plane) : Plane :=
  (∑ i, m i)⁻¹ • ∑ i, m i • x i

/-- `x` is a central configuration for the masses `m`: the bodies are at distinct
points, and there is one real constant `lam` such that, for every body, the Newtonian
acceleration (gravitational constant 1) equals `lam` times its position relative to
the center of mass. -/
def IsCentralConfiguration {n : ℕ} (m : Fin n → ℝ) (x : Fin n → Plane) : Prop :=
  Function.Injective x ∧
    ∃ lam : ℝ, ∀ i : Fin n,
      ∑ j ∈ Finset.univ.erase i, (m j / ‖x j - x i‖ ^ 3) • (x j - x i)
        = lam • (x i - centerOfMass m x)

/-- Two configurations are similar if one is obtained from the other by a
nonzero scaling, an isometry of the plane, and a translation. -/
def SimilarConfig {n : ℕ} (x y : Fin n → Plane) : Prop :=
  ∃ (a : ℝ) (R : Plane ≃ₗᵢ[ℝ] Plane) (b : Plane),
    a ≠ 0 ∧ ∀ i, y i = a • R (x i) + b

/-- Smale's sixth problem (finiteness of relative equilibria / central configurations):
for every `n` and every choice of positive masses, the planar central configurations
fall into only finitely many similarity classes. -/
def Hypothesis : Prop :=
  ∀ (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 < m i) →
    ∃ S : Set (Fin n → Plane), S.Finite ∧
      ∀ x : Fin n → Plane, IsCentralConfiguration m x →
        ∃ y ∈ S, SimilarConfig y x

-- @@ Stmt
/-- Let `C` be a countable set of positive reals. If `n` points move continuously in the
plane and at every instant form a central configuration for some masses taken from `C`
(the masses may depend on the instant in an arbitrary way), then between any two instants
all mutual distances are multiplied by one common positive factor. -/
def Result : Prop :=
  ∀ C : Set ℝ, C.Countable → (∀ c ∈ C, 0 < c) →
    ∀ (n : ℕ) (x : ℝ → Fin n → Plane), Continuous x →
      (∀ t : ℝ, ∃ m : Fin n → ℝ, (∀ i, m i ∈ C) ∧ IsCentralConfiguration m (x t)) →
        ∀ s t : ℝ, ∃ c : ℝ, 0 < c ∧
          ∀ i j : Fin n, ‖x t i - x t j‖ = c * ‖x s i - x s j‖

-- @@ Proof
/-- Ratio of two mutual distances of a configuration. -/
def distRatio {n : ℕ} (i j k l : Fin n) (x : Fin n → Plane) : ℝ :=
  ‖x i - x j‖ / ‖x k - x l‖

/-- Distance ratios are similarity invariants. -/
theorem distRatio_eq {n : ℕ} {y x : Fin n → Plane} (hs : SimilarConfig y x)
    (i j k l : Fin n) : distRatio i j k l x = distRatio i j k l y := by
  obtain ⟨a, R, b, ha, h⟩ := hs
  have key : ∀ p q : Fin n, ‖x p - x q‖ = |a| * ‖y p - y q‖ := by
    intro p q
    have e : x p - x q = a • R (y p - y q) := by
      rw [h p, h q, map_sub R (y p) (y q), smul_sub]
      abel
    rw [e, norm_smul, Real.norm_eq_abs, LinearIsometryEquiv.norm_map]
  unfold distRatio
  rw [key i j, key k l, mul_div_mul_left _ _ (abs_ne_zero.mpr ha)]

/-- For fixed positive masses, a distance ratio takes finitely many values. -/
theorem ratios_finite (H : Hypothesis) (n : ℕ) (m : Fin n → ℝ) (hm : ∀ i, 0 < m i)
    (i j k l : Fin n) :
    (distRatio i j k l '' {x | IsCentralConfiguration m x}).Finite := by
  obtain ⟨S, hS, hx⟩ := H n m hm
  refine (hS.image (distRatio i j k l)).subset ?_
  rintro _ ⟨x, hc, rfl⟩
  obtain ⟨y, hy, hs⟩ := hx x hc
  exact ⟨y, hy, (distRatio_eq hs i j k l).symm⟩

/-- With masses from a countable set, a distance ratio takes countably many values. -/
theorem ratios_countable (H : Hypothesis) {C : Set ℝ} (hC : C.Countable)
    (hpos : ∀ c ∈ C, 0 < c) {n : ℕ} (i j k l : Fin n) :
    (⋃ g : Fin n → C, distRatio i j k l ''
      {x | IsCentralConfiguration (fun a => (g a : ℝ)) x}).Countable := by
  haveI : Countable C := hC.to_subtype
  exact Set.countable_iUnion fun g =>
    (ratios_finite H n (fun a => (g a : ℝ))
      (fun a => hpos (g a : ℝ) (g a).2) i j k l).countable

theorem le_of_countable_range {f : ℝ → ℝ} (hf : Continuous f)
    (hc : (Set.range f).Countable) (s t : ℝ) : f t ≤ f s := by
  have hsub : Set.Icc (f s) (f t) ⊆ Set.range f :=
    (isPreconnected_range hf).Icc_subset ⟨s, rfl⟩ ⟨t, rfl⟩
  have h0 := (hc.mono hsub).measure_zero (MeasureTheory.volume : MeasureTheory.Measure ℝ)
  rw [Real.volume_Icc, ENNReal.ofReal_eq_zero] at h0
  linarith

/-- A continuous real function on the line with countable range is constant. -/
theorem const_of_countable_range {f : ℝ → ℝ} (hf : Continuous f)
    (hc : (Set.range f).Countable) (s t : ℝ) : f t = f s :=
  le_antisymm (le_of_countable_range hf hc s t) (le_of_countable_range hf hc t s)

theorem scale_eq {A B A' B' : ℝ} (hB : B ≠ 0) (h : A / B = A' / B') :
    A = B / B' * A' := by
  have h1 : A = A / B * B := by field_simp
  calc A = A / B * B := h1
    _ = A' / B' * B := by rw [h]
    _ = B / B' * A' := by ring

theorem main : Hypothesis → Result := by
  intro H C hC hpos n x hx hcen s t
  by_cases hkl : ∃ k l : Fin n, k ≠ l
  · obtain ⟨k, l, hkl⟩ := hkl
    have hne : ∀ u : ℝ, ‖x u k - x u l‖ ≠ 0 := by
      intro u
      obtain ⟨m, _, hc⟩ := hcen u
      exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr (fun e => hkl (hc.1 e)))
    have hpos' : ∀ u : ℝ, 0 < ‖x u k - x u l‖ := fun u =>
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm (hne u))
    refine ⟨‖x t k - x t l‖ / ‖x s k - x s l‖, div_pos (hpos' t) (hpos' s), ?_⟩
    intro i j
    have hi : ∀ a : Fin n, Continuous (fun u => x u a) := fun a =>
      (continuous_apply a).comp hx
    have hf : Continuous (fun u => distRatio i j k l (x u)) := by
      show Continuous (fun u => ‖x u i - x u j‖ / ‖x u k - x u l‖)
      exact Continuous.div ((hi i).sub (hi j)).norm ((hi k).sub (hi l)).norm hne
    have hcount : (Set.range (fun u => distRatio i j k l (x u))).Countable := by
      refine (ratios_countable H hC hpos i j k l).mono ?_
      rintro _ ⟨u, rfl⟩
      obtain ⟨m, hm, hc⟩ := hcen u
      exact Set.mem_iUnion.mpr ⟨fun a => ⟨m a, hm a⟩, x u, hc, rfl⟩
    have h : ‖x t i - x t j‖ / ‖x t k - x t l‖
        = ‖x s i - x s j‖ / ‖x s k - x s l‖ :=
      const_of_countable_range hf hcount s t
    exact scale_eq (hne t) h
  · refine ⟨1, one_pos, fun i j => ?_⟩
    have hij : i = j := by
      by_contra hne
      exact hkl ⟨i, j, hne⟩
    subst hij
    simp
