-- @@ Hyp
/-- The Euclidean plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- Every coloring of the Euclidean plane with six colors has two points at
distance exactly 1 with the same color. Equivalently, the chromatic number of the
plane (Hadwiger–Nelson problem) is at least 7. -/
def Hypothesis : Prop :=
  ∀ c : Plane → Fin 6, ∃ x y : Plane, dist x y = 1 ∧ c x = c y

-- @@ Stmt
/-- For every real function on the plane and every distance `r > 0`, two points at
distance `r` have values whose difference lies within `1` of a multiple of `6`:
the plane admits no circular `6`-coloring (into `ℝ / 6ℤ`) at any scale. -/
def Result : Prop :=
  ∀ (f : Plane → ℝ) (r : ℝ), 0 < r →
    ∃ x y : Plane, dist x y = r ∧ ∃ k : ℤ, |f x - f y - 6 * (k : ℝ)| < 1

-- @@ Proof
lemma floor_close (a b : ℝ) (h : ⌊a⌋ % 6 = ⌊b⌋ % 6) :
    ∃ k : ℤ, |a - b - 6 * (k : ℝ)| < 1 := by
  obtain ⟨m, hm⟩ : ∃ m : ℤ, ⌊a⌋ - ⌊b⌋ = 6 * m := ⟨(⌊a⌋ - ⌊b⌋) / 6, by omega⟩
  refine ⟨m, ?_⟩
  have hm' : (⌊a⌋ : ℝ) - (⌊b⌋ : ℝ) = 6 * (m : ℝ) := by exact_mod_cast hm
  have h1 := Int.floor_le a
  have h2 := Int.lt_floor_add_one a
  have h3 := Int.floor_le b
  have h4 := Int.lt_floor_add_one b
  rw [abs_lt]
  constructor <;> linarith

lemma toNat_mod_lt (t : ℤ) : (t % 6).toNat < 6 := by
  have h0 : 0 ≤ t % 6 := by omega
  have h1 : t % 6 < 6 := by omega
  have h2 := Int.toNat_of_nonneg h0
  omega

theorem main : Hypothesis → Result := by
  intro hH f r hr
  obtain ⟨x, y, hxy, hc⟩ :=
    hH (fun z => (⟨(⌊f (r • z)⌋ % 6).toNat, toNat_mod_lt _⟩ : Fin 6))
  have hv : (⌊f (r • x)⌋ % 6).toNat = (⌊f (r • y)⌋ % 6).toNat :=
    congrArg Fin.val hc
  have hx := Int.toNat_of_nonneg (show 0 ≤ ⌊f (r • x)⌋ % 6 by omega)
  have hy := Int.toNat_of_nonneg (show 0 ≤ ⌊f (r • y)⌋ % 6 by omega)
  have hmod : ⌊f (r • x)⌋ % 6 = ⌊f (r • y)⌋ % 6 := by omega
  obtain ⟨k, hk⟩ := floor_close (f (r • x)) (f (r • y)) hmod
  refine ⟨r • x, r • y, ?_, k, hk⟩
  rw [dist_smul₀, hxy, mul_one, Real.norm_eq_abs, abs_of_pos hr]

theorem reverse : Result → Hypothesis := by
  intro hR c
  obtain ⟨x, y, hxy, k, hk⟩ := hR (fun z => ((c z : ℕ) : ℝ)) 1 one_pos
  refine ⟨x, y, hxy, ?_⟩
  rw [abs_lt] at hk
  obtain ⟨hk1, hk2⟩ := hk
  have e1 : ((c x : ℕ) : ℝ) - ((c y : ℕ) : ℝ) - 6 * (k : ℝ) < 1 := hk2
  have e0 : -1 < ((c x : ℕ) : ℝ) - ((c y : ℕ) : ℝ) - 6 * (k : ℝ) := hk1
  have f1 : (((c x : ℕ) : ℤ) - ((c y : ℕ) : ℤ) - 6 * k : ℤ) < 1 := by
    exact_mod_cast e1
  have f0 : (-1 : ℤ) < ((c x : ℕ) : ℤ) - ((c y : ℕ) : ℤ) - 6 * k := by
    exact_mod_cast e0
  have hx := (c x).isLt
  have hy := (c y).isLt
  apply Fin.ext
  omega
