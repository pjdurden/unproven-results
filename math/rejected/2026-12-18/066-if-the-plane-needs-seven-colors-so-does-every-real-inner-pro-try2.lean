-- @@ Hyp
/-- The Euclidean plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- Every coloring of the Euclidean plane with six colors has two points at
distance exactly 1 with the same color. Equivalently, the chromatic number of the
plane (Hadwiger–Nelson problem) is at least 7. -/
def Hypothesis : Prop :=
  ∀ c : Plane → Fin 6, ∃ x y : Plane, dist x y = 1 ∧ c x = c y

-- @@ Stmt
/-- If the plane needs seven colors, then so does every real inner product space with an
orthonormal pair (at every distance `r > 0`), and in particular Euclidean 3-space at distance 1. -/
def Result : Prop :=
  (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (e : Fin 2 → E),
      Orthonormal ℝ e →
      ∀ r : ℝ, 0 < r → ∀ c : E → Fin 6, ∃ x y : E, dist x y = r ∧ c x = c y) ∧
  (∀ c : EuclideanSpace ℝ (Fin 3) → Fin 6,
      ∃ x y : EuclideanSpace ℝ (Fin 3), dist x y = 1 ∧ c x = c y)

-- @@ Proof
lemma norm_comb {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (e : Fin 2 → F) (he : Orthonormal ℝ e) (a c : ℝ) :
    ‖a • e 0 + c • e 1‖ ^ 2 = a ^ 2 + c ^ 2 := by
  have h0 : _ = (0 : ℝ) := he.2 (show (0 : Fin 2) ≠ 1 by decide)
  have n0 : ‖e 0‖ = 1 := he.1 0
  have n1 : ‖e 1‖ = 1 := he.1 1
  rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
    h0, n0, n1]
  simp only [Real.norm_eq_abs, mul_one, sq_abs, mul_zero, add_zero] <;> ring

def planeBasis := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis

lemma plane_orth : Orthonormal ℝ (⇑planeBasis) := by
  unfold planeBasis
  first
    | exact (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal
    | (rw [OrthonormalBasis.coe_toBasis]; exact (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal)
    | simpa using (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal

lemma plane_decomp (x : Plane) :
    planeBasis.repr x 0 • planeBasis 0 + planeBasis.repr x 1 • planeBasis 1 = x := by
  have := planeBasis.sum_repr x
  rwa [Fin.sum_univ_two] at this

lemma dist_embed_aux {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : Fin 2 → E) (hb : Orthonormal ℝ b) (r : ℝ) (hr : 0 ≤ r) (x y : Plane)
    (a0 a1 c0 c1 : ℝ)
    (hx : a0 • planeBasis 0 + a1 • planeBasis 1 = x)
    (hy : c0 • planeBasis 0 + c1 • planeBasis 1 = y) :
    dist (r • (a0 • b 0 + a1 • b 1)) (r • (c0 • b 0 + c1 • b 1)) = r * dist x y := by
  subst hx hy
  rw [dist_eq_norm, dist_eq_norm, ← smul_sub]
  have e1 : a0 • b 0 + a1 • b 1 - (c0 • b 0 + c1 • b 1)
      = (a0 - c0) • b 0 + (a1 - c1) • b 1 := by
    first | module | (simp only [sub_smul]; abel)
  have e2 : a0 • planeBasis 0 + a1 • planeBasis 1 - (c0 • planeBasis 0 + c1 • planeBasis 1)
      = (a0 - c0) • planeBasis 0 + (a1 - c1) • planeBasis 1 := by
    first | module | (simp only [sub_smul]; abel)
  rw [e1, e2, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]
  congr 1
  rw [← Real.sqrt_sq (norm_nonneg ((a0 - c0) • b 0 + (a1 - c1) • b 1)),
    ← Real.sqrt_sq (norm_nonneg ((a0 - c0) • planeBasis 0 + (a1 - c1) • planeBasis 1)),
    norm_comb b hb, norm_comb _ plane_orth]

lemma r3_orth : Orthonormal ℝ
    (fun i : Fin 2 => (EuclideanSpace.basisFun (Fin 3) ℝ) (Fin.castSucc i)) :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.comp _ (Fin.castSucc_injective 2)

theorem main : Hypothesis → Result := by
  intro h
  have gen : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (e : Fin 2 → E),
      Orthonormal ℝ e →
      ∀ r : ℝ, 0 < r → ∀ c : E → Fin 6, ∃ x y : E, dist x y = r ∧ c x = c y := by
    intro E _ _ e he r hr c
    obtain ⟨x, y, hxy, hc⟩ :=
      h (fun p => c (r • (planeBasis.repr p 0 • e 0 + planeBasis.repr p 1 • e 1)))
    refine ⟨r • (planeBasis.repr x 0 • e 0 + planeBasis.repr x 1 • e 1),
      r • (planeBasis.repr y 0 • e 0 + planeBasis.repr y 1 • e 1), ?_, hc⟩
    rw [dist_embed_aux e he r hr.le x y _ _ _ _ (plane_decomp x) (plane_decomp y), hxy,
      mul_one]
  refine ⟨gen, ?_⟩
  intro c
  exact gen _ _ r3_orth 1 one_pos c
