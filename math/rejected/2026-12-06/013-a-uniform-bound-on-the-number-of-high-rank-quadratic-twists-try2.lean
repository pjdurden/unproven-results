-- @@ Hyp
/-- The Mordell–Weil rank of a Weierstrass curve over `ℚ`, i.e. the `ℤ`-rank of the group
of rational points (including the point at infinity), as a cardinal. -/
def mwRank (W : WeierstrassCurve ℚ) : Cardinal :=
  Module.rank ℤ W.toAffine.Point

/-- Only finitely many elliptic curves over `ℚ`, up to `ℚ`-isomorphism (admissible change
of variables), have rank greater than 21. -/
def Hypothesis : Prop :=
  ∃ S : Finset (WeierstrassCurve ℚ),
    ∀ W : WeierstrassCurve ℚ, W.IsElliptic → (21 : Cardinal) < mwRank W →
      ∃ E ∈ S, ∃ C : WeierstrassCurve.VariableChange ℚ, W = C • E

-- @@ Stmt
/-- The quadratic twist of `y² = x³ + a x + b` by `d`, namely `y² = x³ + a d² x + b d³`. -/
def shortTwist (a b d : ℚ) : WeierstrassCurve ℚ := ⟨0, 0, 0, a * d ^ 2, b * d ^ 3⟩

/-- There is a uniform constant `N` such that in every quadratic twist family of an elliptic
curve `y² = x³ + a x + b` over `ℚ`, at most `N` squarefree twists have rank greater than 21. -/
def Result : Prop :=
  ∃ N : ℕ, ∀ a b : ℚ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
    ∀ T : Finset ℤ, (∀ d ∈ T, Squarefree d ∧ (21 : Cardinal) < mwRank (shortTwist a b d)) →
      T.card ≤ N

-- @@ Proof
lemma shortTwist_isElliptic (a b d : ℚ) (hab : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (hd : d ≠ 0) :
    (shortTwist a b d).IsElliptic := by
  have hΔ : (shortTwist a b d).Δ = -16 * d ^ 6 * (4 * a ^ 3 + 27 * b ^ 2) := by
    first
    | (simp only [shortTwist, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring)
    | (simp [shortTwist, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring)
  have hne : (shortTwist a b d).Δ ≠ 0 := by
    rw [hΔ]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 6 hd)) hab
  first
  | exact ⟨isUnit_iff_ne_zero.mpr hne⟩
  | exact (WeierstrassCurve.isElliptic_iff _).mpr (isUnit_iff_ne_zero.mpr hne)

lemma short_smul_eq {A B A' B' : ℚ} (D : WeierstrassCurve.VariableChange ℚ)
    (h : (⟨0, 0, 0, A', B'⟩ : WeierstrassCurve ℚ) = D • (⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℚ)) :
    ∃ w : ℚ, w ≠ 0 ∧ A' = w ^ 4 * A ∧ B' = w ^ 6 * B := by
  have h1 := congrArg WeierstrassCurve.a₁ h
  have h2 := congrArg WeierstrassCurve.a₂ h
  have h3 := congrArg WeierstrassCurve.a₃ h
  have h4 := congrArg WeierstrassCurve.a₄ h
  have h6 := congrArg WeierstrassCurve.a₆ h
  simp only [WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
    WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
    WeierstrassCurve.variableChange_a₆] at h1 h2 h3 h4 h6
  have hu : ((D.u⁻¹ : ℚˣ) : ℚ) ≠ 0 := Units.ne_zero _
  have hs : D.s = 0 := by
    have e : ((D.u⁻¹ : ℚˣ) : ℚ) * (2 * D.s) = 0 := by linear_combination -h1
    rcases mul_eq_zero.mp e with e | e
    · exact absurd e hu
    · linarith
  simp only [hs] at h2
  have hr : D.r = 0 := by
    have e : ((D.u⁻¹ : ℚˣ) : ℚ) ^ 2 * (3 * D.r) = 0 := by linear_combination -h2
    rcases mul_eq_zero.mp e with e | e
    · exact absurd e (pow_ne_zero 2 hu)
    · linarith
  simp only [hr] at h3
  have ht : D.t = 0 := by
    have e : ((D.u⁻¹ : ℚˣ) : ℚ) ^ 3 * (2 * D.t) = 0 := by linear_combination -h3
    rcases mul_eq_zero.mp e with e | e
    · exact absurd e (pow_ne_zero 3 hu)
    · linarith
  simp only [hs, hr, ht] at h4 h6
  exact ⟨((D.u⁻¹ : ℚˣ) : ℚ), hu, by linear_combination h4, by linear_combination h6⟩

lemma twist_ratio (a b x y : ℚ) (D : WeierstrassCurve.VariableChange ℚ)
    (h : shortTwist a b x = D • shortTwist a b y) :
    ∃ w : ℚ, w ≠ 0 ∧ a * x ^ 2 = w ^ 4 * (a * y ^ 2) ∧ b * x ^ 3 = w ^ 6 * (b * y ^ 3) := by
  have h' : (⟨0, 0, 0, a * x ^ 2, b * x ^ 3⟩ : WeierstrassCurve ℚ) =
      D • (⟨0, 0, 0, a * y ^ 2, b * y ^ 3⟩ : WeierstrassCurve ℚ) := h
  exact short_smul_eq D h'

lemma cube_inj {x q : ℚ} (h : x ^ 3 = q ^ 3) : x = q := by
  have hf : (x - q) * (x ^ 2 + x * q + q ^ 2) = 0 := by linear_combination h
  rcases mul_eq_zero.mp hf with e | e
  · linarith
  · have hq : q ^ 2 = 0 := by nlinarith [sq_nonneg (2 * x + q), sq_nonneg q]
    have hx : x ^ 2 = 0 := by nlinarith [sq_nonneg (x + 2 * q), sq_nonneg x]
    have hq' : q = 0 := by
      first
      | simpa using hq
      | exact (pow_eq_zero_iff two_ne_zero).mp hq
    have hx' : x = 0 := by
      first
      | simpa using hx
      | exact (pow_eq_zero_iff two_ne_zero).mp hx
    rw [hq', hx']

lemma ratio_cases (a b x y w : ℚ) (hab : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (hA : a * x ^ 2 = w ^ 4 * (a * y ^ 2)) (hB : b * x ^ 3 = w ^ 6 * (b * y ^ 3)) :
    x = w ^ 2 * y ∨ x = -(w ^ 2 * y) := by
  by_cases hb : b = 0
  · have ha : a ≠ 0 := by
      intro ha; apply hab; rw [ha, hb]; norm_num
    have h2 : x ^ 2 = (w ^ 2 * y) ^ 2 := by
      apply mul_left_cancel₀ ha; linear_combination hA
    have hf : (x - w ^ 2 * y) * (x + w ^ 2 * y) = 0 := by linear_combination h2
    rcases mul_eq_zero.mp hf with e | e
    · left; linear_combination e
    · right; linear_combination e
  · left
    apply cube_inj
    apply mul_left_cancel₀ hb
    linear_combination hB

lemma sqfree_of_ratio {d d' : ℤ} (hd : Squarefree d) (hd' : Squarefree d') (w : ℚ) (ε : ℤ)
    (hε : ε = 1 ∨ ε = -1) (h : (d' : ℚ) = ε * w ^ 2 * d) : d' = d ∨ d' = -d := by
  have key : w * (w.den : ℚ) = (w.num : ℚ) := by
    first
    | exact Rat.mul_den_eq_num w
    | exact Rat.mul_den_eq_num
  have hQ : (d' : ℚ) * ((w.den : ℚ) * (w.den : ℚ)) = (ε : ℚ) * ((w.num : ℚ) * (w.num : ℚ)) * d := by
    rw [h, ← key]; ring
  have hZ : d' * ((w.den : ℤ) * (w.den : ℤ)) = ε * (w.num * w.num) * d := by
    exact_mod_cast hQ
  have hcop : IsCoprime w.num (w.den : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    first
    | exact w.reduced
    | simpa [Int.gcd] using w.reduced
  have hcop2 : IsCoprime ((w.den : ℤ) * w.den) (w.num * w.num) :=
    (hcop.symm.mul_right hcop.symm).mul_left (hcop.symm.mul_right hcop.symm)
  have hdvd1 : (w.den : ℤ) * w.den ∣ (ε * d) * (w.num * w.num) :=
    ⟨d', by linear_combination -hZ⟩
  have hdvd2 : (w.den : ℤ) * w.den ∣ ε * d := by
    first
    | exact hcop2.dvd_of_dvd_mul_left hdvd1
    | exact hcop2.dvd_of_dvd_mul_right (by rwa [mul_comm] at hdvd1)
  have hdvd3 : (w.den : ℤ) * w.den ∣ d := by
    have e : ε * (ε * d) = d := by rcases hε with rfl | rfl <;> ring
    rw [← e]; exact dvd_mul_of_dvd_right hdvd2 ε
  have hden : (w.den : ℤ) = 1 := by
    have hu := hd _ hdvd3
    have hpos : (0 : ℤ) < w.den := by
      first
      | exact_mod_cast w.den_pos
      | exact_mod_cast w.pos
      | positivity
    rcases Int.isUnit_iff.mp hu with h1 | h1
    · exact h1
    · omega
  have hnum_dvd : w.num * w.num ∣ d' :=
    ⟨ε * d, by linear_combination hZ - d' * ((w.den : ℤ) + 1) * hden⟩
  have hnum : w.num * w.num = 1 := by
    rcases Int.isUnit_iff.mp (hd' _ hnum_dvd) with h1 | h1 <;> rw [h1] <;> norm_num
  rcases hε with rfl | rfl
  · left; linear_combination hZ - d' * ((w.den : ℤ) + 1) * hden + d * hnum
  · right; linear_combination hZ - d' * ((w.den : ℤ) + 1) * hden - d * hnum

theorem main : Hypothesis → Result := by
  rintro ⟨S, hS⟩
  refine ⟨2 * S.card, ?_⟩
  intro a b hab T hT
  classical
  have hex : ∀ d ∈ T, ∃ E ∈ S, ∃ C : WeierstrassCurve.VariableChange ℚ,
      shortTwist a b d = C • E := by
    intro d hd
    obtain ⟨hsq, hr⟩ := hT d hd
    have hd0 : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hsq.ne_zero
    exact hS _ (shortTwist_isElliptic a b d hab hd0) hr
  haveI : Nonempty (WeierstrassCurve.VariableChange ℚ) := ⟨1⟩
  haveI : Nonempty (WeierstrassCurve ℚ) := ⟨⟨0, 0, 0, 0, 0⟩⟩
  choose! f hfS C hC using hex
  have key : ∀ x ∈ T, ∀ y ∈ T, f x = f y → x = y ∨ x = -y := by
    intro x hx y hy hxy
    have hEy : f y = (C y)⁻¹ • shortTwist a b y := by
      rw [hC y hy, inv_smul_smul]
    have h : shortTwist a b x = (C x * (C y)⁻¹) • shortTwist a b y := by
      rw [hC x hx, hxy, hEy, smul_smul]
    obtain ⟨w, _, hA, hB⟩ := twist_ratio a b x y _ h
    have hx' := (hT x hx).1
    have hy' := (hT y hy).1
    rcases ratio_cases a b x y w hab hA hB with h1 | h1
    · exact sqfree_of_ratio hy' hx' w 1 (Or.inl rfl) (by
        rw [h1]
        first
        | (push_cast; ring)
        | norm_num
        | simp)
    · exact sqfree_of_ratio hy' hx' w (-1) (Or.inr rfl) (by
        rw [h1]
        first
        | (push_cast; ring)
        | norm_num
        | simp)
  have hfib : ∀ E ∈ T.image f, (T.filter (fun x => f x = E)).card ≤ 2 := by
    intro E hE
    obtain ⟨d0, hd0, rfl⟩ := Finset.mem_image.mp hE
    calc (T.filter (fun x => f x = f d0)).card ≤ ({d0, -d0} : Finset ℤ).card := by
          apply Finset.card_le_card
          intro x hx
          rw [Finset.mem_filter] at hx
          rcases key x hx.1 d0 hd0 hx.2 with h | h
          · simp [h]
          · simp [h]
      _ ≤ 2 := by
          first
          | exact Finset.card_le_two
          | exact (Finset.card_insert_le _ _).trans (by simp)
  have himg : (T.image f).card ≤ S.card := Finset.card_le_card (by
    intro E hE
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hE
    exact hfS d hd)
  have hcard : T.card ≤ 2 * (T.image f).card := by
    first
    | exact Finset.card_le_mul_card_image T 2 hfib
    | (rw [Finset.card_eq_sum_card_image f T]
       calc _ ≤ ∑ _E ∈ T.image f, 2 := Finset.sum_le_sum hfib
         _ = 2 * (T.image f).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm])
  omega
