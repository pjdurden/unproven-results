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
/-- `x` is a central configuration for masses `m` with the specific constant `lam`. -/
def IsCCWith {n : ℕ} (m : Fin n → ℝ) (x : Fin n → Plane) (lam : ℝ) : Prop :=
  Function.Injective x ∧
    ∀ i : Fin n,
      ∑ j ∈ Finset.univ.erase i, (m j / ‖x j - x i‖ ^ 3) • (x j - x i)
        = lam • (x i - centerOfMass m x)

/-- For positive masses and any two bodies `i`, `j`, the normalized constant
`lam * ‖x i - x j‖ ^ 3` (that is, `-ω² d³` for the relative equilibrium) takes only
finitely many values over all planar central configurations. -/
def Result : Prop :=
  ∀ (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 < m i) → ∀ i j : Fin n,
    {c : ℝ | ∃ (x : Fin n → Plane) (lam : ℝ),
      IsCCWith m x lam ∧ c = lam * ‖x i - x j‖ ^ 3}.Finite

-- @@ Proof
lemma com_affine {n : ℕ} (m : Fin n → ℝ) (hm : (∑ i, m i) ≠ 0) (s : Fin n → Plane)
    (a : ℝ) (R : Plane ≃ₗᵢ[ℝ] Plane) (b : Plane) :
    centerOfMass m (fun i => a • R (s i) + b) = a • R (centerOfMass m s) + b := by
  simp only [centerOfMass]
  have h1 : ∑ i, m i • (a • R (s i) + b) = a • R (∑ i, m i • s i) + (∑ i, m i) • b := by
    rw [map_sum, Finset.smul_sum, Finset.sum_smul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_add, smul_comm a (m i)]
  rw [h1, smul_add, smul_smul _ (∑ i, m i), inv_mul_cancel₀ hm, one_smul, map_smul,
    smul_comm]

lemma ccWith_affine {n : ℕ} (m : Fin n → ℝ) (hm : (∑ i, m i) ≠ 0) (s : Fin n → Plane)
    (mu : ℝ) (hs : IsCCWith m s mu) (a : ℝ) (ha : a ≠ 0) (R : Plane ≃ₗᵢ[ℝ] Plane)
    (b : Plane) :
    IsCCWith m (fun i => a • R (s i) + b) (mu / |a| ^ 3) := by
  obtain ⟨hinj, hs⟩ := hs
  refine ⟨?_, fun i => ?_⟩
  · intro k l hkl
    apply hinj
    have h1 : a • R (s k) + b = a • R (s l) + b := hkl
    have h2 := add_right_cancel h1
    exact R.injective (smul_right_injective Plane ha h2)
  · rw [com_affine m hm s a R b]
    have key : ∀ u v : Plane, (a • R u + b) - (a • R v + b) = a • R (u - v) := by
      intro u v
      rw [map_sub, smul_sub]
      abel
    simp only [key]
    have this : (mu / |a| ^ 3) • (a • R (s i - centerOfMass m s))
        = (a / |a| ^ 3) • R (mu • (s i - centerOfMass m s)) := by
      rw [map_smul, smul_smul, smul_smul]
      congr 1
      ring
    rw [this, ← hs i, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [norm_smul, LinearIsometryEquiv.norm_map, Real.norm_eq_abs, map_smul, smul_smul,
      smul_smul]
    congr 1
    ring

lemma lam_unique {n : ℕ} (m : Fin n → ℝ) (s : Fin n → Plane) (mu mu' : ℝ)
    (h : IsCCWith m s mu) (h' : IsCCWith m s mu') (i j : Fin n) (hij : i ≠ j) :
    mu = mu' := by
  have hex : ∃ k, s k - centerOfMass m s ≠ 0 := by
    by_contra hc
    push_neg at hc
    apply hij
    apply h.1
    have hi := sub_eq_zero.mp (hc i)
    have hj := sub_eq_zero.mp (hc j)
    rw [hi, hj]
  obtain ⟨k, hk⟩ := hex
  have e := (h.2 k).symm.trans (h'.2 k)
  have e2 : (mu - mu') • (s k - centerOfMass m s) = 0 := by
    rw [sub_smul, e, sub_self]
  rcases smul_eq_zero.mp e2 with h0 | h0
  · exact sub_eq_zero.mp h0
  · exact absurd h0 hk

theorem main : Hypothesis → Result := by
  intro H n m hm i j
  by_cases hij : i = j
  · subst hij
    apply (Set.finite_singleton (0:ℝ)).subset
    rintro c ⟨x, lam, -, rfl⟩
    simp
  obtain ⟨S, hSfin, hS⟩ := H n m hm
  have hsum : (∑ k, m k) ≠ 0 := by
    have : 0 < ∑ k, m k := Finset.sum_pos (fun k _ => hm k) ⟨i, Finset.mem_univ i⟩
    exact this.ne'
  classical
  apply (hSfin.image (fun s => if h : ∃ mu, IsCCWith m s mu
      then h.choose * ‖s i - s j‖ ^ 3 else 0)).subset
  rintro c ⟨x, lam, hx, rfl⟩
  obtain ⟨s, hsS, a, R, b, ha, hxs⟩ := hS x ⟨hx.1, lam, hx.2⟩
  refine ⟨s, hsS, ?_⟩
  have hsx : s = fun k => a⁻¹ • R.symm (x k) + (-(a⁻¹ • R.symm b)) := by
    funext k
    rw [hxs k, map_add, map_smul, LinearIsometryEquiv.symm_apply_apply, smul_add,
      smul_smul, inv_mul_cancel₀ ha, one_smul]
    abel
  have hsCC : IsCCWith m s (lam / |a⁻¹| ^ 3) := by
    rw [hsx]
    exact ccWith_affine m hsum x lam hx a⁻¹ (inv_ne_zero ha) R.symm _
  have hex : ∃ mu, IsCCWith m s mu := ⟨_, hsCC⟩
  have hc : hex.choose = lam / |a⁻¹| ^ 3 :=
    lam_unique m s _ _ hex.choose_spec hsCC i j hij
  show (if h : ∃ mu, IsCCWith m s mu then h.choose * ‖s i - s j‖ ^ 3 else 0) = _
  rw [dif_pos hex, hc, hxs i, hxs j,
    show a • R (s i) + b - (a • R (s j) + b) = a • R (s i - s j) by
      rw [map_sub, smul_sub]; abel,
    norm_smul, LinearIsometryEquiv.norm_map, Real.norm_eq_abs, abs_inv, inv_pow,
    div_inv_eq_mul, mul_pow]
  ring
