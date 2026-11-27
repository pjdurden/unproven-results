-- @@ Hyp
/-- A Jordan curve in the Euclidean plane (identified with `ℂ`): the image of the
unit circle under a continuous injective map. -/
def IsJordanCurve (J : Set ℂ) : Prop :=
  ∃ γ : Circle → ℂ, Continuous γ ∧ Function.Injective γ ∧ Set.range γ = J

/-- `a, b, c, d` are the vertices, in counterclockwise order, of a nondegenerate square:
the side vector `b - a` is nonzero, and the other vertices are obtained from it by
rotation by a quarter turn. Every nondegenerate square in the plane arises this way. -/
def IsSquare4 (a b c d : ℂ) : Prop :=
  a ≠ b ∧ d - a = Complex.I * (b - a) ∧ c - b = Complex.I * (b - a)

/-- Inscribed square conjecture (Toeplitz): every Jordan curve in the plane contains
the four vertices of some nondegenerate square. -/
def Hypothesis : Prop :=
  ∀ J : Set ℂ, IsJordanCurve J →
    ∃ a ∈ J, ∃ b ∈ J, ∃ c ∈ J, ∃ d ∈ J, IsSquare4 a b c d

-- @@ Stmt
/-- The four points `a, b, c, d` are pairwise distinct, harmonic (cross ratio condition), and
their sides and diagonals are balanced when weighted by the distances to `p`. -/
def Balanced (p a b c d : ℂ) : Prop :=
  (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) ∧
  ‖a - b‖ * ‖c - p‖ = ‖b - c‖ * ‖a - p‖ ∧
  ‖b - c‖ * ‖d - p‖ = ‖c - d‖ * ‖b - p‖ ∧
  ‖c - d‖ * ‖a - p‖ = ‖d - a‖ * ‖c - p‖ ∧
  ‖d - a‖ * ‖b - p‖ = ‖a - b‖ * ‖d - p‖ ∧
  ‖a - c‖ * ‖b - p‖ * ‖d - p‖ = ‖b - d‖ * ‖a - p‖ * ‖c - p‖ ∧
  (a - b) * (c - d) + (b - c) * (d - a) = 0

/-- On every Jordan curve one can choose, for every point off the curve, a balanced harmonic
quadruple on the curve, in such a way that the quadruple determines the point. -/
def Result : Prop :=
  ∀ J : Set ℂ, IsJordanCurve J →
    ∃ A B C D : ℂ → ℂ,
      (∀ p : ℂ, p ∉ J →
        A p ∈ J ∧ B p ∈ J ∧ C p ∈ J ∧ D p ∈ J ∧ Balanced p (A p) (B p) (C p) (D p)) ∧
      (∀ p : ℂ, p ∉ J → ∀ q : ℂ, q ∉ J →
        A p = A q → B p = B q → D p = D q → p = q)

-- @@ Proof
lemma jordan_inv {J : Set ℂ} (hJ : IsJordanCurve J) {p : ℂ} (hp : p ∉ J) :
    IsJordanCurve ((fun z : ℂ => (z - p)⁻¹) '' J) := by
  obtain ⟨γ, hc, hi, rfl⟩ := hJ
  have hne : ∀ t, γ t - p ≠ 0 := fun t h => hp ⟨t, sub_eq_zero.1 h⟩
  refine ⟨fun t => (γ t - p)⁻¹, (hc.sub continuous_const).inv₀ hne, ?_, ?_⟩
  · intro s t h
    have h' : (γ s - p)⁻¹ = (γ t - p)⁻¹ := h
    have h2 : γ s - p = γ t - p := inv_inj.1 h'
    apply hi
    linear_combination h2
  · exact Set.range_comp (fun z : ℂ => (z - p)⁻¹) γ

lemma diff {p a b x y : ℂ} (hx : x * (a - p) = 1) (hy : y * (b - p) = 1) :
    a - b = (y - x) * (a - p) * (b - p) := by
  linear_combination (b - p) * hx - (a - p) * hy

lemma ne_of_inv {p a x : ℂ} (hx : x * (a - p) = 1) : a - p ≠ 0 := by
  intro h
  rw [h, mul_zero] at hx
  exact zero_ne_one hx

lemma expand {p a b c d x y z w : ℂ} (hx : x * (a - p) = 1) (hy : y * (b - p) = 1)
    (hz : z * (c - p) = 1) (hw : w * (d - p) = 1) (h : IsSquare4 x y z w) :
    y - x ≠ 0 ∧
    a - b = (y - x) * (a - p) * (b - p) ∧
    b - c = Complex.I * (y - x) * (b - p) * (c - p) ∧
    c - d = -((y - x) * (c - p) * (d - p)) ∧
    d - a = -(Complex.I * (y - x) * (d - p) * (a - p)) ∧
    a - c = (1 + Complex.I) * (y - x) * (a - p) * (c - p) ∧
    b - d = (Complex.I - 1) * (y - x) * (b - p) * (d - p) := by
  obtain ⟨hne, h1, h2⟩ := h
  refine ⟨sub_ne_zero.2 (Ne.symm hne), diff hx hy, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination diff hy hz + (b - p) * (c - p) * h2
  · linear_combination diff hz hw + (c - p) * (d - p) * (h1 - h2)
  · linear_combination diff hw hx - (d - p) * (a - p) * h1
  · linear_combination diff hx hz + (a - p) * (c - p) * h2
  · linear_combination diff hy hw + (b - p) * (d - p) * h1

lemma forward {p a b c d x y z w : ℂ} (hx : x * (a - p) = 1) (hy : y * (b - p) = 1)
    (hz : z * (c - p) = 1) (hw : w * (d - p) = 1) (h : IsSquare4 x y z w) :
    Balanced p a b c d := by
  obtain ⟨hu, eab, ebc, ecd, eda, eac, ebd⟩ := expand hx hy hz hw h
  have ha := ne_of_inv hx
  have hb := ne_of_inv hy
  have hc := ne_of_inv hz
  have hd := ne_of_inv hw
  have hI := Complex.I_ne_zero
  have hI1 : (1 + Complex.I : ℂ) ≠ 0 := by
    intro e
    have := congrArg Complex.re e
    simp at this
  have hfac : (Complex.I - 1 : ℂ) = Complex.I * (1 + Complex.I) := by
    linear_combination (-1 : ℂ) * Complex.I_mul_I
  have hI2 : (Complex.I - 1 : ℂ) ≠ 0 := by
    rw [hfac]
    exact mul_ne_zero hI hI1
  have hn : ‖(Complex.I - 1 : ℂ)‖ = ‖(1 + Complex.I : ℂ)‖ := by
    rw [hfac, norm_mul, Complex.norm_I, one_mul]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply sub_ne_zero.1
    rw [eab]
    exact mul_ne_zero (mul_ne_zero hu ha) hb
  · apply sub_ne_zero.1
    rw [eac]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hI1 hu) ha) hc
  · apply Ne.symm
    apply sub_ne_zero.1
    rw [eda]
    exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (mul_ne_zero hI hu) hd) ha)
  · apply sub_ne_zero.1
    rw [ebc]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hI hu) hb) hc
  · apply sub_ne_zero.1
    rw [ebd]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hI2 hu) hb) hd
  · apply sub_ne_zero.1
    rw [ecd]
    exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero hu hc) hd)
  · rw [eab, ebc]
    simp only [norm_mul, norm_neg, Complex.norm_I]
    ring
  · rw [ebc, ecd]
    simp only [norm_mul, norm_neg, Complex.norm_I]
    ring
  · rw [ecd, eda]
    simp only [norm_mul, norm_neg, Complex.norm_I]
    ring
  · rw [eda, eab]
    simp only [norm_mul, norm_neg, Complex.norm_I]
    ring
  · rw [eac, ebd]
    simp only [norm_mul, hn]
    ring
  · rw [eab, ecd, ebc, eda]
    linear_combination
      (-(y - x) ^ 2 * (a - p) * (b - p) * (c - p) * (d - p)) * Complex.I_mul_I

lemma lin {p a b c d x y z w : ℂ} (hx : x * (a - p) = 1) (hy : y * (b - p) = 1)
    (hz : z * (c - p) = 1) (hw : w * (d - p) = 1) (h : IsSquare4 x y z w) :
    (d - a) * (b - p) = Complex.I * (b - a) * (d - p) := by
  obtain ⟨_, eab, _, _, eda, _, _⟩ := expand hx hy hz hw h
  linear_combination (b - p) * eda + Complex.I * (d - p) * eab

theorem main : Hypothesis → Result := by
  intro H J hJ
  have key : ∀ p : ℂ, ∃ a b c d : ℂ, p ∉ J →
      (a ∈ J ∧ b ∈ J ∧ c ∈ J ∧ d ∈ J ∧ Balanced p a b c d ∧
        (d - a) * (b - p) = Complex.I * (b - a) * (d - p)) := by
    intro p
    by_cases hp : p ∈ J
    · exact ⟨0, 0, 0, 0, fun h => absurd hp h⟩
    · obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, _, ⟨c, hc, rfl⟩, _, ⟨d, hd, rfl⟩, hs⟩ :=
        H _ (jordan_inv hJ hp)
      have hn : ∀ z ∈ J, (z - p)⁻¹ * (z - p) = 1 := by
        intro z hz
        apply inv_mul_cancel₀
        intro h
        apply hp
        rw [← sub_eq_zero.1 h]
        exact hz
      exact ⟨a, b, c, d, fun _ => ⟨ha, hb, hc, hd,
        forward (hn a ha) (hn b hb) (hn c hc) (hn d hd) hs,
        lin (hn a ha) (hn b hb) (hn c hc) (hn d hd) hs⟩⟩
  choose A B C D hQ using key
  refine ⟨A, B, C, D, ?_, ?_⟩
  · intro p hp
    obtain ⟨h1, h2, h3, h4, h5, _⟩ := hQ p hp
    exact ⟨h1, h2, h3, h4, h5⟩
  · intro p hp q hq e1 e2 e3
    obtain ⟨_, _, _, _, hb, l1⟩ := hQ p hp
    obtain ⟨_, _, _, _, _, l2⟩ := hQ q hq
    rw [← e1, ← e2, ← e3] at l2
    by_contra hne
    have h1 : ((D p - A p) - Complex.I * (B p - A p)) * (q - p) = 0 := by
      linear_combination l1 - l2
    rcases mul_eq_zero.1 h1 with h | h
    · have h2 : (D p - A p) * (B p - D p) = 0 := by
        linear_combination l1 - (D p - p) * h
      obtain ⟨⟨_, _, had, _, hbd, _⟩, _⟩ := hb
      rcases mul_eq_zero.1 h2 with h3 | h3
      · exact had (sub_eq_zero.1 h3).symm
      · exact hbd (sub_eq_zero.1 h3)
    · exact hne (sub_eq_zero.1 h).symm

lemma nsq (z : ℂ) : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]

lemma core {u v t : ℂ} (hu : u ≠ 0) (h : t * (u + v) = 2 * u * v)
    (h1 : ‖v‖ = ‖u‖) (h2 : ‖t - u‖ = ‖u‖) :
    t = u + v ∧ (v = Complex.I * u ∨ v = -(Complex.I * u)) := by
  obtain ⟨ω, rfl⟩ : ∃ ω : ℂ, v = ω * u :=
    ⟨v * u⁻¹, by rw [mul_assoc, inv_mul_cancel₀ hu, mul_one]⟩
  have hun : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
  have n1 : ‖ω‖ = 1 := by
    rw [norm_mul] at h1
    exact mul_right_cancel₀ hun (by rw [h1, one_mul])
  have k : (t - u) * (1 + ω) = u * (ω - 1) :=
    mul_right_cancel₀ hu (by linear_combination h)
  have n2 : ‖1 + ω‖ = ‖ω - 1‖ := by
    have h3 : ‖(t - u) * (1 + ω)‖ = ‖u * (ω - 1)‖ := by rw [k]
    rw [norm_mul, norm_mul, h2] at h3
    exact mul_left_cancel₀ hun h3
  have e : ‖1 + ω‖ ^ 2 = ‖ω - 1‖ ^ 2 := by rw [n2]
  rw [nsq (1 + ω), nsq (ω - 1)] at e
  simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im,
    Complex.sub_re, Complex.sub_im] at e
  have hre : ω.re = 0 := by linear_combination e / 4
  have e1 : ω.re * ω.re + ω.im * ω.im = 1 := by
    rw [← nsq ω, n1]
    norm_num
  have him : ω.im * ω.im = 1 := by
    rw [hre] at e1
    linarith
  have hw : ω = Complex.I ∨ ω = -Complex.I := by
    rcases mul_self_eq_one_iff.1 him with h3 | h3
    · left
      exact Complex.ext (by simp [hre]) (by simp [h3])
    · right
      exact Complex.ext (by simp [hre]) (by simp [h3])
  have hw2 : ω * ω = -1 := by
    rcases hw with h3 | h3
    · rw [h3]
      exact Complex.I_mul_I
    · rw [h3, neg_mul_neg]
      exact Complex.I_mul_I
  have hne : 1 + ω ≠ 0 := by
    intro h3
    have h4 := congrArg Complex.re h3
    simp [hre] at h4
  have ht : (t - (u + ω * u)) * (1 + ω) = 0 := by
    linear_combination k - u * hw2
  refine ⟨sub_eq_zero.1 ((mul_eq_zero.1 ht).resolve_right hne), ?_⟩
  rcases hw with h3 | h3
  · left
    rw [h3]
  · right
    rw [h3, neg_mul]

lemma backward {p a b c d x y z w : ℂ} (hx : x * (a - p) = 1) (hy : y * (b - p) = 1)
    (hz : z * (c - p) = 1) (hw : w * (d - p) = 1) (h : Balanced p a b c d) :
    IsSquare4 x y z w ∨ IsSquare4 x w z y := by
  obtain ⟨⟨hab, _, had, _, _, _⟩, s1, _, _, s4, _, hh⟩ := h
  have ha := ne_of_inv hx
  have hb := ne_of_inv hy
  have hc := ne_of_inv hz
  have hd := ne_of_inv hw
  have hxy : x ≠ y := fun e => hab (sub_eq_zero.1 (by rw [diff hx hy, e]; ring))
  have hxw : x ≠ w := fun e => had (sub_eq_zero.1 (by rw [diff hx hw, e]; ring))
  rw [diff hx hy, diff hz hw, diff hy hz, diff hw hx] at hh
  have hP : (a - p) * (b - p) * (c - p) * (d - p) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hc) hd
  have hm : ((y - x) * (w - z) + (z - y) * (x - w)) *
      ((a - p) * (b - p) * (c - p) * (d - p)) = 0 := by
    linear_combination hh
  have hH : (y - x) * (w - z) + (z - y) * (x - w) = 0 :=
    (mul_eq_zero.1 hm).resolve_right hP
  have na := norm_ne_zero_iff.2 ha
  have nb := norm_ne_zero_iff.2 hb
  have nc := norm_ne_zero_iff.2 hc
  have nd := norm_ne_zero_iff.2 hd
  rw [diff hx hy, diff hy hz] at s1
  rw [diff hw hx, diff hx hy] at s4
  simp only [norm_mul] at s1 s4
  have N1 : ‖a - p‖ * ‖b - p‖ * ‖c - p‖ ≠ 0 := mul_ne_zero (mul_ne_zero na nb) nc
  have N4 : ‖a - p‖ * ‖b - p‖ * ‖d - p‖ ≠ 0 := mul_ne_zero (mul_ne_zero na nb) nd
  have q4 : ‖x - w‖ * (‖a - p‖ * ‖b - p‖ * ‖d - p‖)
      = ‖y - x‖ * (‖a - p‖ * ‖b - p‖ * ‖d - p‖) := by
    linear_combination s4
  have q1 : ‖z - y‖ * (‖a - p‖ * ‖b - p‖ * ‖c - p‖)
      = ‖y - x‖ * (‖a - p‖ * ‖b - p‖ * ‖c - p‖) := by
    linear_combination (-1 : ℝ) * s1
  have h1 : ‖w - x‖ = ‖y - x‖ := by
    rw [norm_sub_rev w x]
    exact mul_right_cancel₀ N4 q4
  have h2 : ‖(z - x) - (y - x)‖ = ‖y - x‖ := by
    rw [show (z - x) - (y - x) = z - y by ring]
    exact mul_right_cancel₀ N1 q1
  have h0 : (z - x) * ((y - x) + (w - x)) = 2 * (y - x) * (w - x) := by
    linear_combination (-1 : ℂ) * hH
  obtain ⟨ht, hv | hv⟩ := core (sub_ne_zero.2 (Ne.symm hxy)) h0 h1 h2
  · left
    refine ⟨hxy, hv, ?_⟩
    linear_combination ht + hv
  · right
    refine ⟨hxw, ?_, ?_⟩
    · linear_combination (-Complex.I) * hv + (y - x) * Complex.I_mul_I
    · linear_combination ht + (-Complex.I) * hv + (y - x) * Complex.I_mul_I

lemma exists_off {J : Set ℂ} (hJ : IsJordanCurve J) : ∃ m : ℂ, m ∉ J := by
  obtain ⟨γ, hc, _, rfl⟩ := hJ
  obtain ⟨M, hM⟩ := (isCompact_range hc).exists_bound_of_continuousOn
    (f := fun z : ℂ => z.re) Complex.continuous_re.continuousOn
  refine ⟨((M + 1 : ℝ) : ℂ), fun h => ?_⟩
  have h1 : ‖(((M + 1 : ℝ) : ℂ)).re‖ ≤ M := hM _ h
  rw [Complex.ofReal_re, Real.norm_eq_abs] at h1
  linarith [le_abs_self (M + 1)]

theorem reverse : Result → Hypothesis := by
  intro R J hJ
  obtain ⟨m, hm⟩ := exists_off hJ
  have hn : ∀ s ∈ J, s - m ≠ 0 := by
    intro s hs h
    apply hm
    rw [← sub_eq_zero.1 h]
    exact hs
  have hK := jordan_inv hJ hm
  have h0 : (0 : ℂ) ∉ ((fun z : ℂ => (z - m)⁻¹) '' J) := by
    rintro ⟨s, hs, h⟩
    have h' : (s - m)⁻¹ = 0 := h
    exact hn s hs (inv_eq_zero.1 h')
  obtain ⟨A, B, C, D, hQ, _⟩ := R _ hK
  obtain ⟨⟨a, ha, ea⟩, ⟨b, hb, eb⟩, ⟨c, hc, ec⟩, ⟨d, hd, ed⟩, hbal⟩ := hQ 0 h0
  have hx : ∀ s ∈ J, ∀ S : ℂ, (s - m)⁻¹ = S → (s - m) * (S - 0) = 1 := by
    intro s hs S e
    rw [← e, sub_zero]
    exact mul_inv_cancel₀ (hn s hs)
  rcases backward (hx a ha _ ea) (hx b hb _ eb) (hx c hc _ ec) (hx d hd _ ed) hbal
    with hs | hs
  · obtain ⟨h1, h2, h3⟩ := hs
    refine ⟨a, ha, b, hb, c, hc, d, hd, fun e => h1 (by rw [e]), ?_, ?_⟩
    · linear_combination h2
    · linear_combination h3
  · obtain ⟨h1, h2, h3⟩ := hs
    refine ⟨a, ha, d, hd, c, hc, b, hb, fun e => h1 (by rw [e]), ?_, ?_⟩
    · linear_combination h2
    · linear_combination h3
