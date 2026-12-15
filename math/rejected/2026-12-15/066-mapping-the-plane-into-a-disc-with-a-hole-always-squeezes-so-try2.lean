-- @@ Hyp
/-- The Euclidean plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- Every coloring of the Euclidean plane with six colors has two points at
distance exactly 1 with the same color. Equivalently, the chromatic number of the
plane (Hadwiger–Nelson problem) is at least 7. -/
def Hypothesis : Prop :=
  ∀ c : Plane → Fin 6, ∃ x y : Plane, dist x y = 1 ∧ c x = c y

-- @@ Stmt
/-- For every hole size `δ > 0` there are constants `ρ < 1` and `L > 0` such that every map `f`
from the plane to the closed unit disc with the hole `‖z‖ < δ` removed has, near every point `p`
and for every distance `d > 0`, two points at distance exactly `d`, both within `L * d` of `p`,
whose images are at most `ρ` apart. No regularity of `f` is assumed. -/
def Result : Prop :=
  ∀ δ : ℝ, 0 < δ →
    ∃ ρ : ℝ, ρ < 1 ∧ ∃ L : ℝ, 0 < L ∧
      ∀ f : Plane → Plane, (∀ x : Plane, δ ≤ ‖f x‖ ∧ ‖f x‖ ≤ 1) →
        ∀ p : Plane, ∀ d : ℝ, 0 < d →
          ∃ x y : Plane, dist x p ≤ L * d ∧ dist y p ≤ L * d ∧ dist x y = d ∧
            dist (f x) (f y) ≤ ρ

-- @@ Proof
/-- Cone estimate when the first coordinates are ordered. -/
theorem cone_aux (a b a' b' : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (ha' : 0 < a') (hb' : 0 ≤ b')
    (n : a ^ 2 + a * b + b ^ 2 ≤ 1) (n' : a' ^ 2 + a' * b' + b' ^ 2 ≤ 1) (h : a' ≤ a) :
    (a - a') ^ 2 + (a - a') * (b - b') + (b - b') ^ 2 < 1 := by
  have hp : 0 ≤ a - a' := sub_nonneg.mpr h
  rcases le_total b' b with hq | hq
  · have hq' : 0 ≤ b - b' := sub_nonneg.mpr hq
    nlinarith [mul_pos ha' ha, mul_nonneg ha'.le hp, mul_nonneg ha.le hb',
      mul_nonneg ha'.le hq', mul_nonneg hb' hb, mul_nonneg hb' hq']
  · have hr : 0 ≤ b' - b := sub_nonneg.mpr hq
    rcases le_total (b' - b) (a - a') with hc | hc
    · have hc' : 0 ≤ (a - a') - (b' - b) := sub_nonneg.mpr hc
      nlinarith [mul_nonneg hr hc', mul_pos ha' ha, mul_nonneg ha'.le hp,
        mul_nonneg ha.le hb, mul_nonneg hb hb]
    · have hc' : 0 ≤ (b' - b) - (a - a') := sub_nonneg.mpr hc
      nlinarith [mul_nonneg hp hc', mul_pos ha' ha', mul_nonneg ha'.le hb',
        mul_nonneg hb hb', mul_nonneg hb hr]

/-- Two points of a half-open 60 degree cone, of length at most 1, are less than 1 apart. -/
theorem cone (a b a' b' : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (ha' : 0 < a') (hb' : 0 ≤ b')
    (n : a ^ 2 + a * b + b ^ 2 ≤ 1) (n' : a' ^ 2 + a' * b' + b' ^ 2 ≤ 1) :
    (a - a') ^ 2 + (a - a') * (b - b') + (b - b') ^ 2 < 1 := by
  rcases le_total a' a with h | h
  · exact cone_aux a b a' b' ha hb ha' hb' n n' h
  · have := cone_aux a' b' a b ha' hb' ha hb n' n h
    nlinarith [this]

/-- The six half-open sectors, in coordinates along two unit vectors at 60 degrees. -/
def Sec (k : Fin 6) (u v : ℝ) : Prop :=
  (k = 0 ∧ 0 < u ∧ 0 ≤ v) ∨ (k = 1 ∧ 0 < u + v ∧ u ≤ 0) ∨ (k = 2 ∧ 0 < v ∧ u + v ≤ 0) ∨
  (k = 3 ∧ u < 0 ∧ v ≤ 0) ∨ (k = 4 ∧ u + v < 0 ∧ 0 ≤ u) ∨ (k = 5 ∧ v < 0 ∧ 0 ≤ u + v)

theorem sec_exists (u v : ℝ) (h : 0 < u ^ 2 + u * v + v ^ 2) : ∃ k : Fin 6, Sec k u v := by
  unfold Sec
  by_cases h0 : 0 < u ∧ 0 ≤ v
  · exact ⟨0, Or.inl ⟨rfl, h0⟩⟩
  by_cases h1 : 0 < u + v ∧ u ≤ 0
  · exact ⟨1, Or.inr (Or.inl ⟨rfl, h1⟩)⟩
  by_cases h2 : 0 < v ∧ u + v ≤ 0
  · exact ⟨2, Or.inr (Or.inr (Or.inl ⟨rfl, h2⟩))⟩
  by_cases h3 : u < 0 ∧ v ≤ 0
  · exact ⟨3, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h3⟩)))⟩
  by_cases h4 : u + v < 0 ∧ 0 ≤ u
  · exact ⟨4, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h4⟩))))⟩
  have hv : v < 0 := by
    by_contra hv0
    have hv1 : 0 ≤ v := not_lt.mp hv0
    have hu : u ≤ 0 := not_lt.mp fun h' => h0 ⟨h', hv1⟩
    have hs : u + v ≤ 0 := not_lt.mp fun h' => h1 ⟨h', hu⟩
    have hv2 : v ≤ 0 := not_lt.mp fun h' => h2 ⟨h', hs⟩
    have hu2 : 0 ≤ u := not_lt.mp fun h' => h3 ⟨h', hv2⟩
    have e1 : u = 0 := le_antisymm hu hu2
    have e2 : v = 0 := le_antisymm hv2 hv1
    rw [e1, e2] at h
    norm_num at h
  have hs : 0 ≤ u + v := by
    by_contra hs0
    have hs1 : u + v < 0 := not_le.mp hs0
    have hu : u < 0 := not_le.mp fun h' => h4 ⟨hs1, h'⟩
    exact h3 ⟨hu, hv.le⟩
  exact ⟨5, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hv, hs⟩))))⟩

theorem sec_close (k : Fin 6) (u v u' v' : ℝ) (h : Sec k u v) (h' : Sec k u' v')
    (n : u ^ 2 + u * v + v ^ 2 ≤ 1) (n' : u' ^ 2 + u' * v' + v' ^ 2 ≤ 1) :
    (u - u') ^ 2 + (u - u') * (v - v') + (v - v') ^ 2 < 1 := by
  unfold Sec at h h'
  rcases h with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ |
      ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ <;>
    rcases h' with ⟨hk, h3, h4⟩ | ⟨hk, h3, h4⟩ | ⟨hk, h3, h4⟩ | ⟨hk, h3, h4⟩ |
      ⟨hk, h3, h4⟩ | ⟨hk, h3, h4⟩ <;>
    first
    | exact absurd hk (by decide)
    | linarith [cone u v u' v' (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith)]
    | linarith [cone (u + v) (-u) (u' + v') (-u') (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith)]
    | linarith [cone v (-u - v) v' (-u' - v') (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith)]
    | linarith [cone (-u) (-v) (-u') (-v') (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith)]
    | linarith [cone (-u - v) u (-u' - v') u' (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith)]
    | linarith [cone (-v) (u + v) (-v') (u' + v') (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith)]

theorem nsq (z : Plane) : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
  have h : (0 : ℝ) ≤ ∑ i : Fin 2, ‖z i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt h, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]

theorem sub_coord (z w : Plane) (i : Fin 2) : (z - w) i = z i - w i := by
  first
  | rfl
  | simp

/-- The number `1 / √3`. -/
def rt : ℝ := Real.sqrt 3 / 3

theorem rt_sq : rt ^ 2 = 1 / 3 := by
  have h : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  unfold rt
  rw [div_pow, h]
  norm_num

theorem hexN (x y : ℝ) :
    (x - rt * y) ^ 2 + (x - rt * y) * (2 * rt * y) + (2 * rt * y) ^ 2 = x ^ 2 + y ^ 2 := by
  linear_combination (3 * y ^ 2) * rt_sq

/-- First coordinate along unit vectors at 60 degrees. -/
def cU (z : Plane) : ℝ := z 0 - rt * z 1

/-- Second coordinate along unit vectors at 60 degrees. -/
def cV (z : Plane) : ℝ := 2 * rt * z 1

theorem coord_norm (z : Plane) : cU z ^ 2 + cU z * cV z + cV z ^ 2 = ‖z‖ ^ 2 := by
  rw [nsq]
  exact hexN (z 0) (z 1)

theorem close_of_sec (k : Fin 6) (z w : Plane) (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (h : Sec k (cU z) (cV z)) (h' : Sec k (cU w) (cV w)) : dist z w < 1 := by
  have nz : cU z ^ 2 + cU z * cV z + cV z ^ 2 ≤ 1 := by
    rw [coord_norm]
    nlinarith [norm_nonneg z]
  have nw : cU w ^ 2 + cU w * cV w + cV w ^ 2 ≤ 1 := by
    rw [coord_norm]
    nlinarith [norm_nonneg w]
  have h1 := sec_close k _ _ _ _ h h' nz nw
  have h2 : (cU z - cU w) ^ 2 + (cU z - cU w) * (cV z - cV w) + (cV z - cV w) ^ 2
      = (z 0 - w 0) ^ 2 + (z 1 - w 1) ^ 2 := by
    have h3 := hexN (z 0 - w 0) (z 1 - w 1)
    unfold cU cV
    linear_combination h3
  have h4 := nsq (z - w)
  rw [sub_coord, sub_coord] at h4
  have h5 : ‖z - w‖ ^ 2 < 1 := by
    rw [h4, ← h2]
    exact h1
  rw [dist_eq_norm]
  by_contra hcon
  have h6 : 1 ≤ ‖z - w‖ := not_lt.mp hcon
  nlinarith [h5, h6]

/-- The only use of the hypothesis: six sectors are six colors. -/
theorem no_map (H : Hypothesis) (φ : Plane → Plane) (h0 : ∀ x, 0 < ‖φ x‖)
    (h1 : ∀ x, ‖φ x‖ ≤ 1) : ∃ x y : Plane, dist x y = 1 ∧ dist (φ x) (φ y) < 1 := by
  have hs : ∀ x : Plane, ∃ k : Fin 6, Sec k (cU (φ x)) (cV (φ x)) := by
    intro x
    apply sec_exists
    rw [coord_norm]
    exact pow_pos (h0 x) 2
  choose k hk using hs
  obtain ⟨x, y, hxy, hc⟩ := H k
  have hy : Sec (k x) (cU (φ y)) (cV (φ y)) := by
    rw [hc]
    exact hk y
  exact ⟨x, y, hxy, close_of_sec (k x) _ _ (h1 x) (h1 y) (hk x) hy⟩

theorem move_near (p x : Plane) {d L : ℝ} (hd : 0 < d) (hx : ‖x‖ ≤ L) :
    dist (p + d • x) p ≤ L * d := by
  have h := mul_le_mul_of_nonneg_right hx hd.le
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hd.le]
  linarith

theorem move_dist (p x y : Plane) {d : ℝ} (hd : 0 < d) (h : dist x y = 1) :
    dist (p + d • x) (p + d • y) = d := by
  have h' : ‖x - y‖ = 1 := by
    rw [← dist_eq_norm]
    exact h
  rw [dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul, h', mul_one,
    Real.norm_of_nonneg hd.le]

theorem main : Hypothesis → Result := by
  intro H
  unfold Result
  intro δ hδ
  by_contra hcon
  have hbad : ∀ n : ℕ, ∃ f : Plane → Plane, (∀ x : Plane, δ ≤ ‖f x‖ ∧ ‖f x‖ ≤ 1) ∧
      ∃ p : Plane, ∃ d : ℝ, 0 < d ∧ ∀ x y : Plane, dist x p ≤ ((n : ℝ) + 1) * d →
        dist y p ≤ ((n : ℝ) + 1) * d → dist x y = d →
          1 - 1 / ((n : ℝ) + 1) < dist (f x) (f y) := by
    intro n
    by_contra hn
    apply hcon
    refine ⟨1 - 1 / ((n : ℝ) + 1), ?_, (n : ℝ) + 1, ?_, ?_⟩
    · have h : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    · positivity
    · intro f hf p d hd
      by_contra hno
      apply hn
      refine ⟨f, hf, p, d, hd, ?_⟩
      intro x y hx hy hxy
      by_contra hlt
      exact hno ⟨x, y, hx, hy, hxy, not_lt.mp hlt⟩
  choose f hf p d hd hsep using hbad
  obtain ⟨F, hF⟩ : ∃ F : Ultrafilter ℕ, (F : Filter ℕ) ≤ Filter.atTop :=
    ⟨Ultrafilter.of Filter.atTop, Ultrafilter.of_le _⟩
  have hlim : ∀ x : Plane, ∃ z : Plane,
      Filter.Tendsto (fun n : ℕ => f n (p n + d n • x)) (F : Filter ℕ) (nhds z) := by
    intro x
    have ht : Filter.Tendsto (fun n : ℕ => f n (p n + d n • x)) (F : Filter ℕ)
        (Filter.principal (Metric.closedBall (0 : Plane) 1)) := by
      rw [Filter.tendsto_principal]
      exact Filter.Eventually.of_forall fun n => mem_closedBall_zero_iff.mpr (hf n _).2
    obtain ⟨z, _, hz⟩ := (isCompact_closedBall (0 : Plane) 1).ultrafilter_le_nhds
      (F.map fun n : ℕ => f n (p n + d n • x)) ht
    exact ⟨z, hz⟩
  choose φ hφ using hlim
  have hlow : ∀ x, δ ≤ ‖φ x‖ := fun x =>
    ge_of_tendsto (hφ x).norm (Filter.Eventually.of_forall fun n => (hf n _).1)
  have hupp : ∀ x, ‖φ x‖ ≤ 1 := fun x =>
    le_of_tendsto (hφ x).norm (Filter.Eventually.of_forall fun n => (hf n _).2)
  obtain ⟨x, y, hxy, hlt⟩ := no_map H φ (fun x => lt_of_lt_of_le hδ (hlow x)) hupp
  have hdist := (hφ x).dist (hφ y)
  have h1 : Filter.Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 1)) (F : Filter ℕ)
      (nhds (1 : ℝ)) := by
    have h0 : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) Filter.atTop (nhds (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 := (h0.mono_left hF).const_sub (1 : ℝ)
    rw [sub_zero] at h2
    exact h2
  obtain ⟨N, hN⟩ := exists_nat_ge (max ‖x‖ ‖y‖)
  have hev : ∀ᶠ n : ℕ in (F : Filter ℕ),
      1 - 1 / ((n : ℝ) + 1) ≤ dist (f n (p n + d n • x)) (f n (p n + d n • y)) := by
    filter_upwards [(Filter.eventually_ge_atTop N).filter_mono hF] with n hn
    have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hx : ‖x‖ ≤ (n : ℝ) + 1 := by linarith [le_max_left ‖x‖ ‖y‖]
    have hy : ‖y‖ ≤ (n : ℝ) + 1 := by linarith [le_max_right ‖x‖ ‖y‖]
    exact (hsep n _ _ (move_near (p n) x (hd n) hx) (move_near (p n) y (hd n) hy)
      (move_dist (p n) x y (hd n) hxy)).le
  have hge : (1 : ℝ) ≤ dist (φ x) (φ y) := le_of_tendsto_of_tendsto h1 hdist hev
  linarith

/-- Twice the first coordinates of the vertices of a regular hexagon of side 1. -/
def ha : Fin 6 → ℤ := ![2, 1, -1, -2, -1, 1]

/-- The second coordinates of the same vertices, in units of `√3 / 2`. -/
def hb : Fin 6 → ℤ := ![0, 1, 1, 0, -1, -1]

theorem hex_int_norm : ∀ i : Fin 6, ha i * ha i + 3 * (hb i * hb i) = 4 := by
  first
  | decide
  | decide +kernel

theorem hex_int_sep : ∀ i j : Fin 6, i ≠ j →
    4 ≤ (ha i - ha j) * (ha i - ha j) + 3 * ((hb i - hb j) * (hb i - hb j)) := by
  first
  | decide
  | decide +kernel

/-- The vertices of a regular hexagon inscribed in the unit circle. -/
def hexV (i : Fin 6) : Plane := !₂[(ha i : ℝ) / 2, (hb i : ℝ) * (Real.sqrt 3 / 2)]

theorem hexV_zero (i : Fin 6) : hexV i 0 = (ha i : ℝ) / 2 := by
  first
  | rfl
  | simp [hexV]

theorem hexV_one (i : Fin 6) : hexV i 1 = (hb i : ℝ) * (Real.sqrt 3 / 2) := by
  first
  | rfl
  | simp [hexV]

theorem hexV_norm (i : Fin 6) : ‖hexV i‖ = 1 := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h : (ha i : ℝ) * (ha i : ℝ) + 3 * ((hb i : ℝ) * (hb i : ℝ)) = 4 := by
    exact_mod_cast hex_int_norm i
  have h1 := nsq (hexV i)
  rw [hexV_zero, hexV_one] at h1
  have h2 : ‖hexV i‖ ^ 2 = 1 := by
    rw [h1]
    linear_combination ((hb i : ℝ) ^ 2 / 4) * hs + (1 / 4) * h
  have h3 := norm_nonneg (hexV i)
  apply le_antisymm
  · nlinarith [h2, h3]
  · nlinarith [h2, h3]

theorem hexV_sep (i j : Fin 6) (hij : i ≠ j) : 1 ≤ dist (hexV i) (hexV j) := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h : (4 : ℝ) ≤ ((ha i : ℝ) - (ha j : ℝ)) * ((ha i : ℝ) - (ha j : ℝ))
      + 3 * (((hb i : ℝ) - (hb j : ℝ)) * ((hb i : ℝ) - (hb j : ℝ))) := by
    exact_mod_cast hex_int_sep i j hij
  have h1 := nsq (hexV i - hexV j)
  rw [sub_coord, sub_coord, hexV_zero, hexV_zero, hexV_one, hexV_one] at h1
  have h2 : ‖hexV i - hexV j‖ ^ 2 =
      (((ha i : ℝ) - (ha j : ℝ)) * ((ha i : ℝ) - (ha j : ℝ))
      + 3 * (((hb i : ℝ) - (hb j : ℝ)) * ((hb i : ℝ) - (hb j : ℝ)))) / 4 := by
    rw [h1]
    linear_combination (((hb i : ℝ) - (hb j : ℝ)) ^ 2 / 4) * hs
  have h3 : 1 ≤ ‖hexV i - hexV j‖ ^ 2 := by
    rw [h2]
    linarith
  have h4 := norm_nonneg (hexV i - hexV j)
  rw [dist_eq_norm]
  by_contra hcon
  have h5 : ‖hexV i - hexV j‖ < 1 := not_le.mp hcon
  nlinarith [h3, h4, h5]

/-- The converse: the result gives back the hypothesis. -/
theorem reverse : Result → Hypothesis := by
  intro R c
  unfold Result at R
  obtain ⟨ρ, hρ, L, _, h⟩ := R 1 one_pos
  obtain ⟨x, y, _, _, hxy, hle⟩ := h (fun x => hexV (c x))
    (fun x => ⟨(hexV_norm (c x)).ge, (hexV_norm (c x)).le⟩) 0 1 one_pos
  have hle' : dist (hexV (c x)) (hexV (c y)) ≤ ρ := hle
  refine ⟨x, y, hxy, ?_⟩
  by_contra hne
  have hge := hexV_sep (c x) (c y) hne
  linarith
