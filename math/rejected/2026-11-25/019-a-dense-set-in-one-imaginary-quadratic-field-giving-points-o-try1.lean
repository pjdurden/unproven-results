-- @@ Hyp
/-- The Erdős–Ulam problem: there is a dense subset of the Euclidean plane
all of whose pairwise Euclidean distances are rational numbers. -/
def Hypothesis : Prop :=
  ∃ S : Set (EuclideanSpace ℝ (Fin 2)),
    Dense S ∧ ∀ x ∈ S, ∀ y ∈ S, ∃ q : ℚ, dist x y = (q : ℝ)

-- @@ Stmt
/-- The imaginary quadratic field `Q(√(-d))` inside the complex numbers:
numbers `a + b √d i` with `a`, `b` rational. -/
def quadField (d : ℚ) : Set ℂ :=
  {z | ∃ a b : ℚ, z.re = (a : ℝ) ∧ z.im = (b : ℝ) * Real.sqrt (d : ℝ)}

/-- `t` is a nonzero rational number times the square of an element of `Q(√(-d))`. -/
def RatTimesSquare (d : ℚ) (t : ℂ) : Prop :=
  ∃ q : ℚ, q ≠ 0 ∧ ∃ w ∈ quadField d, t = ((q : ℝ) : ℂ) * w ^ 2

/-- One dense set `T` in an imaginary quadratic field such that every polynomial with
distinct roots in `T` takes at every point of `T` a value that is a nonzero rational
times a square of the field. -/
def Result : Prop :=
  ∃ d : ℚ, 0 < d ∧ ∃ T : Set ℂ, Dense T ∧ T ⊆ quadField d ∧
    ∀ F : Finset ℂ, (∀ a ∈ F, a ∈ T) → ∀ z ∈ T,
      RatTimesSquare d (F.prod (fun a => z - a))

-- @@ Proof
lemma normSq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  have h : ‖z‖ ^ 2 = Complex.normSq z := by
    first
      | exact (Complex.normSq_eq_norm_sq z).symm
      | exact Complex.sq_norm z
  rw [h, Complex.normSq_apply]
  ring

lemma pick {s : Set ℂ} (hs : Dense s) (U : Set ℂ) (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ x, x ∈ s ∧ x ∈ U := by
  obtain ⟨x, hxU, hxs⟩ := hs.inter_open_nonempty U ho hne
  exact ⟨x, hxs, hxU⟩

lemma step1 (h : Hypothesis) : ∃ S : Set ℂ, Dense S ∧
    ∀ x ∈ S, ∀ y ∈ S, ∃ q : ℚ, ‖x - y‖ = (q : ℝ) := by
  obtain ⟨S, hS, hq⟩ := h
  obtain ⟨φ⟩ : Nonempty (EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ) :=
    ⟨Complex.orthonormalBasisOneI.repr.symm⟩
  refine ⟨φ '' S, φ.surjective.denseRange.dense_image φ.continuous hS, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  obtain ⟨q, h⟩ := hq x hx y hy
  exact ⟨q, by rw [← dist_eq_norm, φ.isometry.dist_eq, h]⟩

lemma step2 (h : Hypothesis) : ∃ T : Set ℂ, Dense T ∧ (0 : ℂ) ∈ T ∧ (1 : ℂ) ∈ T ∧
    ∀ x ∈ T, ∀ y ∈ T, ∃ q : ℚ, ‖x - y‖ = (q : ℝ) := by
  obtain ⟨S, hS, hq⟩ := step1 h
  obtain ⟨p0, h0, _⟩ := pick hS Set.univ isOpen_univ Set.univ_nonempty
  obtain ⟨p1, h1, hne⟩ := pick hS ({p0}ᶜ) isOpen_compl_singleton ⟨p0 + 1, by simp⟩
  have hne' : p1 ≠ p0 := by simpa using hne
  have hp : p1 - p0 ≠ 0 := sub_ne_zero.mpr hne'
  have hs : Function.Surjective (fun z : ℂ => (z - p0) / (p1 - p0)) := fun w =>
    ⟨w * (p1 - p0) + p0, by
      show (w * (p1 - p0) + p0 - p0) / (p1 - p0) = w
      rw [add_sub_cancel_right, mul_div_cancel_right₀ _ hp]⟩
  have hc : Continuous (fun z : ℂ => (z - p0) / (p1 - p0)) := by
    simp only [div_eq_mul_inv]
    exact (continuous_id.sub continuous_const).mul continuous_const
  refine ⟨(fun z : ℂ => (z - p0) / (p1 - p0)) '' S,
    hs.denseRange.dense_image hc hS, ⟨p0, h0, by simp⟩, ⟨p1, h1, div_self hp⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  obtain ⟨q, hq1⟩ := hq x hx y hy
  obtain ⟨r, hr⟩ := hq p1 h1 p0 h0
  refine ⟨q / r, ?_⟩
  have e : (x - p0) / (p1 - p0) - (y - p0) / (p1 - p0) = (x - y) / (p1 - p0) := by
    rw [← sub_div]
    congr 1
    ring
  show ‖(x - p0) / (p1 - p0) - (y - p0) / (p1 - p0)‖ = _
  rw [e, norm_div, hq1, hr, Rat.cast_div]

lemma step3 {T : Set ℂ} (hT : Dense T) (h0 : (0 : ℂ) ∈ T) (h1 : (1 : ℂ) ∈ T)
    (hq : ∀ x ∈ T, ∀ y ∈ T, ∃ q : ℚ, ‖x - y‖ = (q : ℝ)) :
    ∃ d : ℚ, 0 < d ∧ T ⊆ quadField d := by
  have key : ∀ z ∈ T, ∃ a : ℚ, z.re = (a : ℝ) := by
    intro z hz
    obtain ⟨r, hr⟩ := hq z hz 0 h0
    obtain ⟨s, hs⟩ := hq z hz 1 h1
    have e1 := normSq_eq (z - 0)
    have e2 := normSq_eq (z - 1)
    rw [hr] at e1
    rw [hs] at e2
    simp only [Complex.sub_re, Complex.sub_im, Complex.zero_re, Complex.zero_im,
      Complex.one_re, Complex.one_im, sub_zero] at e1 e2
    refine ⟨(r ^ 2 - s ^ 2 + 1) / 2, ?_⟩
    push_cast
    linarith
  have inner : ∀ z ∈ T, ∀ w ∈ T, ∃ c : ℚ, z.im * w.im = (c : ℝ) := by
    intro z hz w hw
    obtain ⟨a, ha⟩ := key z hz
    obtain ⟨b, hb⟩ := key w hw
    obtain ⟨r, hr⟩ := hq z hz 0 h0
    obtain ⟨s, hs⟩ := hq w hw 0 h0
    obtain ⟨t, ht⟩ := hq z hz w hw
    have e1 := normSq_eq (z - 0)
    have e2 := normSq_eq (w - 0)
    have e3 := normSq_eq (z - w)
    rw [hr] at e1
    rw [hs] at e2
    rw [ht] at e3
    simp only [Complex.sub_re, Complex.sub_im, Complex.zero_re, Complex.zero_im,
      sub_zero] at e1 e2 e3
    rw [ha] at e1 e3
    rw [hb] at e2 e3
    refine ⟨(r ^ 2 + s ^ 2 - t ^ 2) / 2 - a * b, ?_⟩
    push_cast
    linarith
  obtain ⟨z0, hz0, hpos⟩ := pick hT {z : ℂ | 0 < z.im}
    (isOpen_lt continuous_const Complex.continuous_im) ⟨Complex.I, by simp⟩
  change 0 < z0.im at hpos
  obtain ⟨d, hd⟩ := inner z0 hz0 z0 hz0
  have hs : Real.sqrt (d : ℝ) = z0.im := by
    rw [← hd]
    exact Real.sqrt_mul_self hpos.le
  have hne : z0.im ≠ 0 := hpos.ne'
  refine ⟨d, ?_, ?_⟩
  · have h : (0 : ℝ) < (d : ℝ) := by
      rw [← hd]
      exact mul_pos hpos hpos
    exact_mod_cast h
  · intro z hz
    obtain ⟨a, ha⟩ := key z hz
    obtain ⟨c, hc⟩ := inner z hz z0 hz0
    refine ⟨a, c / d, ha, ?_⟩
    rw [hs, Rat.cast_div, ← hc, ← hd]
    field_simp

lemma qf_mul {d : ℚ} (hd : 0 < d) {v w : ℂ} (hv : v ∈ quadField d)
    (hw : w ∈ quadField d) : v * w ∈ quadField d := by
  obtain ⟨a, b, ha, hb⟩ := hv
  obtain ⟨a', b', ha', hb'⟩ := hw
  have hd' : (0 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd.le
  have hs : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) := Real.mul_self_sqrt hd'
  refine ⟨a * a' - b * b' * d, a * b' + b * a', ?_, ?_⟩
  · rw [Complex.mul_re, ha, hb, ha', hb']
    push_cast
    linear_combination (-(b : ℝ) * (b' : ℝ)) * hs
  · rw [Complex.mul_im, ha, hb, ha', hb']
    push_cast
    ring

lemma qf_sub {d : ℚ} {v w : ℂ} (hv : v ∈ quadField d)
    (hw : w ∈ quadField d) : v - w ∈ quadField d := by
  obtain ⟨a, b, ha, hb⟩ := hv
  obtain ⟨a', b', ha', hb'⟩ := hw
  exact ⟨a - a', b - b', by rw [Complex.sub_re, ha, ha', Rat.cast_sub],
    by rw [Complex.sub_im, hb, hb', Rat.cast_sub, sub_mul]⟩

lemma hilbert {d : ℚ} {t : ℂ} (ht : t ∈ quadField d) (r : ℚ) (hr : ‖t‖ = (r : ℝ)) :
    RatTimesSquare d t := by
  have e := normSq_eq t
  rw [hr] at e
  obtain ⟨a, b, ha, hb⟩ := ht
  rw [ha] at e
  by_cases hsum : a + r = 0
  · have har : (a : ℝ) = -(r : ℝ) := by
      have h : ((a + r : ℚ) : ℝ) = 0 := by
        rw [hsum]
        simp
      rw [Rat.cast_add] at h
      linarith
    have him : t.im = 0 := by
      rw [har] at e
      have h : t.im ^ 2 = 0 := by linarith
      exact (pow_eq_zero_iff two_ne_zero).mp h
    by_cases ha0 : a = 0
    · refine ⟨1, one_ne_zero, 0, ⟨0, 0, by simp, by simp⟩, ?_⟩
      apply Complex.ext
      · rw [ha, ha0]
        simp
      · rw [him]
        simp
    · refine ⟨a, ha0, 1, ⟨1, 0, by simp, by simp⟩, ?_⟩
      apply Complex.ext
      · rw [ha]
        simp
      · rw [him]
        simp
  · refine ⟨1 / (2 * (a + r)), ?_, t + ((r : ℝ) : ℂ), ⟨a + r, b, ?_, ?_⟩, ?_⟩
    · exact one_div_ne_zero (mul_ne_zero two_ne_zero hsum)
    · rw [Complex.add_re, Complex.ofReal_re, ha, Rat.cast_add]
    · rw [Complex.add_im, Complex.ofReal_im, add_zero, hb]
    · have hR : (a : ℝ) + (r : ℝ) ≠ 0 := by exact_mod_cast hsum
      have hw2 : (t + ((r : ℝ) : ℂ)) ^ 2
          = ((2 * ((a : ℝ) + (r : ℝ)) : ℝ) : ℂ) * t := by
        rw [pow_two]
        apply Complex.ext
        · simp only [Complex.mul_re, Complex.add_re, Complex.add_im,
            Complex.ofReal_re, Complex.ofReal_im]
          rw [ha]
          linear_combination e
        · simp only [Complex.mul_im, Complex.add_re, Complex.add_im,
            Complex.ofReal_re, Complex.ofReal_im]
          rw [ha]
          ring
      have hc : ((2 * (a + r) : ℚ) : ℝ) = 2 * ((a : ℝ) + (r : ℝ)) := by
        simp
      have hone : ((1 / (2 * (a + r)) : ℚ) : ℝ) * (2 * ((a : ℝ) + (r : ℝ))) = 1 := by
        rw [Rat.cast_div, Rat.cast_one, hc]
        exact one_div_mul_cancel (mul_ne_zero two_ne_zero hR)
      rw [hw2, ← mul_assoc, ← Complex.ofReal_mul, hone, Complex.ofReal_one, one_mul]

theorem main : Hypothesis → Result := by
  intro h
  obtain ⟨T, hT, h0, h1, hq⟩ := step2 h
  obtain ⟨d, hd, hK⟩ := step3 hT h0 h1 hq
  refine ⟨d, hd, T, hT, hK, ?_⟩
  intro F hF z hz
  refine Finset.prod_induction (fun a => z - a) (RatTimesSquare d) ?_ ?_ ?_
  · rintro x y ⟨q, hq0, v, hv, rfl⟩ ⟨q', hq0', w, hw, rfl⟩
    refine ⟨q * q', mul_ne_zero hq0 hq0', v * w, qf_mul hd hv hw, ?_⟩
    rw [Rat.cast_mul, Complex.ofReal_mul]
    ring
  · exact ⟨1, one_ne_zero, 1, ⟨1, 0, by simp, by simp⟩, by simp⟩
  · intro a ha
    have haT := hF a ha
    obtain ⟨r, hr⟩ := hq z hz a haT
    exact hilbert (qf_sub (hK hz) (hK haT)) r hr

theorem reverse : Result → Hypothesis := by
  rintro ⟨d, hd, T, hT, _, h⟩
  have hd' : (0 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd.le
  obtain ⟨φ⟩ : Nonempty (ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    ⟨Complex.orthonormalBasisOneI.repr⟩
  refine ⟨φ '' T, φ.surjective.denseRange.dense_image φ.continuous hT, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  have hF : ∀ a ∈ ({y} : Finset ℂ), a ∈ T := by
    intro a ha
    rw [Finset.mem_singleton.mp ha]
    exact hy
  obtain ⟨q, _, w, ⟨a, b, ha, hb⟩, e⟩ := h {y} hF x hx
  rw [Finset.prod_singleton] at e
  refine ⟨|q| * (a ^ 2 + b ^ 2 * d), ?_⟩
  rw [φ.isometry.dist_eq, dist_eq_norm, e, norm_mul, norm_pow, normSq_eq w, ha, hb,
    Complex.norm_real, Real.norm_eq_abs, mul_pow, Real.sq_sqrt hd']
  push_cast
  try ring
