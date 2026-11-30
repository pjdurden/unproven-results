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
/-- Four pairwise distinct points with cross-ratio `-1` (a harmonic quadruple). -/
def IsHarmonic (a b c d : ℂ) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    (a - b) * (c - d) + (a - d) * (c - b) = 0

/-- Ordered harmonic quadruples with all four points on `J`. -/
def harmonicQuads (J : Set ℂ) : Set (ℂ × ℂ × ℂ × ℂ) :=
  {q | q.1 ∈ J ∧ q.2.1 ∈ J ∧ q.2.2.1 ∈ J ∧ q.2.2.2 ∈ J ∧
    IsHarmonic q.1 q.2.1 q.2.2.1 q.2.2.2}

/-- Every Jordan curve contains uncountably many harmonic quadruples. -/
def Result : Prop :=
  ∀ J : Set ℂ, IsJordanCurve J → ¬ (harmonicQuads J).Countable

-- @@ Proof
def parPoly (a b c d p : ℂ) : ℂ :=
  (b - p) * (d - p) * ((a - p) + (c - p)) - (a - p) * (c - p) * ((b - p) + (d - p))

lemma parPoly_eq (a b c d p : ℂ) :
    parPoly a b c d p = ((b + d) - (a + c)) * p ^ 2 + (2 * (a * c - b * d)) * p
      + ((a + c) * b * d - (b + d) * a * c) := by
  unfold parPoly; ring

lemma no_three_roots {a b c d p₁ p₂ p₃ : ℂ} (hab : a ≠ b) (hbc : b ≠ c)
    (h₁ : parPoly a b c d p₁ = 0) (h₂ : parPoly a b c d p₂ = 0)
    (h₃ : parPoly a b c d p₃ = 0) (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃) :
    False := by
  rw [parPoly_eq] at h₁ h₂ h₃
  have e12 : (p₁ - p₂) * (((b + d) - (a + c)) * (p₁ + p₂) + 2 * (a * c - b * d)) = 0 := by
    linear_combination h₁ - h₂
  have e13 : (p₁ - p₃) * (((b + d) - (a + c)) * (p₁ + p₃) + 2 * (a * c - b * d)) = 0 := by
    linear_combination h₁ - h₃
  have f12 := (mul_eq_zero.mp e12).resolve_left (sub_ne_zero.mpr h12)
  have f13 := (mul_eq_zero.mp e13).resolve_left (sub_ne_zero.mpr h13)
  have g : ((b + d) - (a + c)) * (p₂ - p₃) = 0 := by linear_combination f12 - f13
  have hα : (b + d) - (a + c) = 0 := (mul_eq_zero.mp g).resolve_right (sub_ne_zero.mpr h23)
  have hβ : 2 * (a * c - b * d) = 0 := by linear_combination f12 - (p₁ + p₂) * hα
  have key : (b - a) * (b - c) = 0 := by linear_combination b * hα + (1 / 2 : ℂ) * hβ
  rcases mul_eq_zero.mp key with h | h
  · exact hab (sub_eq_zero.mp h).symm
  · exact hbc (sub_eq_zero.mp h)

lemma finite_of_no_three {S : Set ℂ}
    (h : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → x ≠ z → y ≠ z → False) : S.Finite := by
  rcases S.subsingleton_or_nontrivial with hs | hs
  · exact hs.finite
  · obtain ⟨x, hx, y, hy, hxy⟩ := hs
    refine (Set.toFinite ({x, y} : Set ℂ)).subset ?_
    intro z hz
    by_contra hne
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne
    exact h x hx y hy z hz hxy (Ne.symm hne.1) (Ne.symm hne.2)

lemma sq_distinct {A B C D : ℂ} (h : IsSquare4 A B C D) :
    A ≠ C ∧ A ≠ D ∧ B ≠ C ∧ B ≠ D ∧ C ≠ D := by
  obtain ⟨hAB, h1, h2⟩ := h
  have hu : B - A ≠ 0 := sub_ne_zero.mpr (Ne.symm hAB)
  have hI1 : (1 + Complex.I) ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp at this
  have hI2 : (Complex.I - 1) ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp at this
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have : (1 + Complex.I) * (B - A) = 0 := by linear_combination -h - h2
    exact mul_ne_zero hI1 hu this
  · intro h
    have : Complex.I * (B - A) = 0 := by linear_combination -h - h1
    exact mul_ne_zero Complex.I_ne_zero hu this
  · intro h
    have : Complex.I * (B - A) = 0 := by linear_combination -h - h2
    exact mul_ne_zero Complex.I_ne_zero hu this
  · intro h
    have : (Complex.I - 1) * (B - A) = 0 := by linear_combination -h - h1
    exact mul_ne_zero hI2 hu this
  · intro h
    have : B - A = 0 := by linear_combination h + h1 - h2
    exact hu this

lemma wild_inv_sub_inv {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    x⁻¹ - y⁻¹ = (y - x) * (x⁻¹ * y⁻¹) := by
  have hx' : x * x⁻¹ = 1 := mul_inv_cancel₀ hx
  have hy' : y * y⁻¹ = 1 := mul_inv_cancel₀ hy
  linear_combination y⁻¹ * hx' - x⁻¹ * hy'

lemma cross_inv {A B C D : ℂ} (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (hD : D ≠ 0)
    (h1 : D - A = Complex.I * (B - A)) (h2 : C - B = Complex.I * (B - A)) :
    (A⁻¹ - B⁻¹) * (C⁻¹ - D⁻¹) + (A⁻¹ - D⁻¹) * (C⁻¹ - B⁻¹) = 0 := by
  have hE : (B - A) * (D - C) + (D - A) * (B - C) = 0 := by
    linear_combination ((B - A) - Complex.I * (B - A)) * h1
      + (-(B - A) - Complex.I * (B - A) - (D - A - Complex.I * (B - A))) * h2
      - (B - A) ^ 2 * Complex.I_sq
  rw [wild_inv_sub_inv hA hB, wild_inv_sub_inv hC hD, wild_inv_sub_inv hA hD,
    wild_inv_sub_inv hC hB]
  linear_combination (A⁻¹ * B⁻¹ * C⁻¹ * D⁻¹) * hE

lemma harmonic_of_inv_square {a b c d p : ℂ} (ha : a ≠ p) (hb : b ≠ p) (hc : c ≠ p)
    (hd : d ≠ p) (hsq : IsSquare4 (a - p)⁻¹ (b - p)⁻¹ (c - p)⁻¹ (d - p)⁻¹) :
    IsHarmonic a b c d := by
  obtain ⟨hAC, hAD, hBC, hBD, hCD⟩ := sq_distinct hsq
  obtain ⟨hAB, h1, h2⟩ := hsq
  have nz : ∀ x : ℂ, x ≠ p → (x - p)⁻¹ ≠ 0 := fun x hx => inv_ne_zero (sub_ne_zero.mpr hx)
  have key := cross_inv (nz a ha) (nz b hb) (nz c hc) (nz d hd) h1 h2
  simp only [inv_inv] at key
  refine ⟨fun h => hAB (by rw [h]), fun h => hAC (by rw [h]), fun h => hAD (by rw [h]),
    fun h => hBC (by rw [h]), fun h => hBD (by rw [h]), fun h => hCD (by rw [h]), ?_⟩
  linear_combination key

lemma parPoly_zero {a b c d p : ℂ} (ha : a ≠ p) (hb : b ≠ p) (hc : c ≠ p) (hd : d ≠ p)
    (hsq : IsSquare4 (a - p)⁻¹ (b - p)⁻¹ (c - p)⁻¹ (d - p)⁻¹) : parPoly a b c d p = 0 := by
  obtain ⟨-, h1, h2⟩ := hsq
  have hpar : (a - p)⁻¹ + (c - p)⁻¹ = (b - p)⁻¹ + (d - p)⁻¹ := by
    linear_combination h2 - h1
  have ea : (a - p) * (a - p)⁻¹ = 1 := mul_inv_cancel₀ (sub_ne_zero.mpr ha)
  have eb : (b - p) * (b - p)⁻¹ = 1 := mul_inv_cancel₀ (sub_ne_zero.mpr hb)
  have ec : (c - p) * (c - p)⁻¹ = 1 := mul_inv_cancel₀ (sub_ne_zero.mpr hc)
  have ed : (d - p) * (d - p)⁻¹ = 1 := mul_inv_cancel₀ (sub_ne_zero.mpr hd)
  unfold parPoly
  linear_combination (a - p) * (b - p) * (c - p) * (d - p) * hpar
    - (b - p) * (c - p) * (d - p) * ea - (a - p) * (b - p) * (d - p) * ec
    + (a - p) * (c - p) * (d - p) * eb + (a - p) * (b - p) * (c - p) * ed

theorem main : Hypothesis → Result := by
  intro H J hJ hcount
  obtain ⟨γ, hcont, hinj, hrange⟩ := hJ
  have hK : IsCompact J := by
    rw [← hrange]
    exact isCompact_range hcont
  obtain ⟨R, hR⟩ := (hK.image Complex.continuous_re).bddAbove
  have hRJ : ∀ z ∈ J, z.re ≤ R := fun z hz => hR (Set.mem_image_of_mem Complex.re hz)
  have hfin : ∀ q ∈ harmonicQuads J,
      {p : ℂ | parPoly q.1 q.2.1 q.2.2.1 q.2.2.2 p = 0}.Finite := by
    intro q hq
    have hq' : q.1 ∈ J ∧ q.2.1 ∈ J ∧ q.2.2.1 ∈ J ∧ q.2.2.2 ∈ J ∧
        IsHarmonic q.1 q.2.1 q.2.2.1 q.2.2.2 := hq
    obtain ⟨-, -, -, -, hH⟩ := hq'
    obtain ⟨hab, -, -, hbc, -, -, -⟩ := hH
    apply finite_of_no_three
    intro x hx y hy z hz hxy hxz hyz
    simp only [Set.mem_setOf_eq] at hx hy hz
    exact no_three_roots hab hbc hx hy hz hxy hxz hyz
  obtain ⟨Bad, hBad⟩ : ∃ Bad : Set ℂ,
      Bad = ⋃ q ∈ harmonicQuads J, {p : ℂ | parPoly q.1 q.2.1 q.2.2.1 q.2.2.2 p = 0} :=
    ⟨_, rfl⟩
  have hBc : Bad.Countable := by
    rw [hBad]
    exact hcount.biUnion fun q hq => (hfin q hq).countable
  obtain ⟨t, htR, htB⟩ : ∃ t : ℝ, R < t ∧ (t : ℂ) ∉ Bad := by
    by_contra hcon
    push_neg at hcon
    have hsub : Set.Ioi R ⊆ Complex.ofReal ⁻¹' Bad := fun s hs => hcon s hs
    have h0 := (hBc.preimage Complex.ofReal_injective).measure_zero MeasureTheory.volume
    have h1 : MeasureTheory.volume (Set.Ioi R) = 0 := MeasureTheory.measure_mono_null hsub h0
    rw [Real.volume_Ioi] at h1
    exact ENNReal.top_ne_zero h1
  obtain ⟨p, hp⟩ : ∃ p : ℂ, p = (t : ℂ) := ⟨_, rfl⟩
  rw [← hp] at htB
  have hpJ : ∀ z ∈ J, z ≠ p := by
    intro z hz hzp
    have h1 := hRJ z hz
    rw [hzp, hp, Complex.ofReal_re] at h1
    linarith
  have hJ' : IsJordanCurve ((fun z => (z - p)⁻¹) '' J) := by
    refine ⟨(fun z => (z - p)⁻¹) ∘ γ, ?_, ?_, ?_⟩
    · exact (hcont.sub continuous_const).inv₀ fun u =>
        sub_ne_zero.mpr (hpJ _ (by rw [← hrange]; exact Set.mem_range_self u))
    · intro u v huv
      apply hinj
      have h' : (γ u - p)⁻¹ = (γ v - p)⁻¹ := huv
      exact sub_left_injective (inv_injective h')
    · rw [Set.range_comp, hrange]
  obtain ⟨W1, hW1, W2, hW2, W3, hW3, W4, hW4, hsq⟩ := H _ hJ'
  obtain ⟨a, ha, rfl⟩ := hW1
  obtain ⟨b, hb, rfl⟩ := hW2
  obtain ⟨c, hc, rfl⟩ := hW3
  obtain ⟨d, hd, rfl⟩ := hW4
  have hsq' : IsSquare4 (a - p)⁻¹ (b - p)⁻¹ (c - p)⁻¹ (d - p)⁻¹ := hsq
  have hq : ((a, b, c, d) : ℂ × ℂ × ℂ × ℂ) ∈ harmonicQuads J := by
    show a ∈ J ∧ b ∈ J ∧ c ∈ J ∧ d ∈ J ∧ IsHarmonic a b c d
    exact ⟨ha, hb, hc, hd,
      harmonic_of_inv_square (hpJ a ha) (hpJ b hb) (hpJ c hc) (hpJ d hd) hsq'⟩
  apply htB
  rw [hBad, Set.mem_iUnion₂]
  exact ⟨(a, b, c, d), hq, parPoly_zero (hpJ a ha) (hpJ b hb) (hpJ c hc) (hpJ d hd) hsq'⟩
