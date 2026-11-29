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
/-- The quadratic twist of `y² = x³ + a x + b` by `d`, i.e. `d y² = x³ + a x + b`,
in Weierstrass form `Y² = X³ + a d² X + b d³`. -/
def twist (a b d : ℚ) : WeierstrassCurve ℚ :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := a * d ^ 2, a₆ := b * d ^ 3 }

/-- There is a uniform bound `N` such that every elliptic curve `y² = x³ + a x + b` over `ℚ`
has at most `N` quadratic twists by squarefree integers with Mordell–Weil rank above 21. -/
def Result : Prop :=
  ∃ N : ℕ, ∀ a b : ℚ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
    ∀ T : Finset ℤ, (∀ d ∈ T, Squarefree d ∧ (21 : Cardinal) < mwRank (twist a b (d : ℚ))) →
      T.card ≤ N

-- @@ Proof
lemma twist_Δ (a b d : ℚ) : (twist a b d).Δ = -16 * (4 * a ^ 3 + 27 * b ^ 2) * d ^ 6 := by
  simp only [twist, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

lemma twist_isElliptic {a b : ℚ} (hab : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) {d : ℚ} (hd : d ≠ 0) :
    (twist a b d).IsElliptic :=
  ⟨by
    rw [twist_Δ]
    exact isUnit_iff_ne_zero.mpr
      (mul_ne_zero (mul_ne_zero (by norm_num) hab) (pow_ne_zero 6 hd))⟩

lemma dvd_of_coprime' {x y z : ℤ} (H : IsCoprime x y) (h : x ∣ y * z) : x ∣ z := by
  obtain ⟨u, v, huv⟩ := H
  have hz : z = x * (u * z) + v * (y * z) := by linear_combination (-z) * huv
  rw [hz]
  exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right h _)

lemma sqf_neg {d : ℤ} (hd : Squarefree d) : Squarefree (-d) :=
  fun x hx => hd x (dvd_neg.mp hx)

lemma sq_rat_eq {d e : ℤ} (hd : Squarefree d) (he : Squarefree e) (q : ℚ)
    (h : (d : ℚ) = q ^ 2 * e) : d = e := by
  have hmn : q * (q.den : ℚ) = q.num := Rat.mul_den_eq_num q
  have key : (d : ℚ) * (q.den : ℚ) ^ 2 = (q.num : ℚ) ^ 2 * e := by
    linear_combination (q.den : ℚ) ^ 2 * h + (e : ℚ) * (q * q.den + q.num) * hmn
  have keyZ : d * (q.den : ℤ) ^ 2 = q.num ^ 2 * e := by exact_mod_cast key
  have hcop : IsCoprime q.num (q.den : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    exact q.reduced
  have hc2 : IsCoprime ((q.den : ℤ) ^ 2) (q.num ^ 2) := hcop.symm.pow
  have hm2 : (q.den : ℤ) ^ 2 ∣ e :=
    dvd_of_coprime' hc2 ⟨d, by linear_combination -keyZ⟩
  have hmu : IsUnit (q.den : ℤ) := he _ (by rw [← pow_two]; exact hm2)
  have hm1 : (q.den : ℤ) ^ 2 = 1 := by
    rcases Int.isUnit_iff.mp hmu with h' | h' <;> rw [h'] <;> norm_num
  rw [hm1, mul_one] at keyZ
  have hnu : IsUnit q.num := hd _ (by rw [← pow_two]; exact ⟨e, keyZ⟩)
  have hn1 : q.num ^ 2 = 1 := by
    rcases Int.isUnit_iff.mp hnu with h' | h' <;> rw [h'] <;> norm_num
  rw [hn1, one_mul] at keyZ
  exact keyZ

lemma twist_iso {a b : ℚ} (hab : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) {d d' : ℤ}
    (hd : Squarefree d) (hd' : Squarefree d') (C : WeierstrassCurve.VariableChange ℚ)
    (h : twist a b d' = C • twist a b d) : d' = d ∨ d' = -d := by
  have hu : ((C.u⁻¹ : ℚˣ) : ℚ) ≠ 0 := Units.ne_zero _
  have h1 := congrArg WeierstrassCurve.a₁ h
  have h2 := congrArg WeierstrassCurve.a₂ h
  have h3 := congrArg WeierstrassCurve.a₃ h
  have h4 := congrArg WeierstrassCurve.a₄ h
  have h6 := congrArg WeierstrassCurve.a₆ h
  rw [WeierstrassCurve.variableChange_a₁] at h1
  rw [WeierstrassCurve.variableChange_a₂] at h2
  rw [WeierstrassCurve.variableChange_a₃] at h3
  rw [WeierstrassCurve.variableChange_a₄] at h4
  rw [WeierstrassCurve.variableChange_a₆] at h6
  simp only [twist] at h1 h2 h3 h4 h6
  have hs : C.s = 0 := by
    have h' : ((C.u⁻¹ : ℚˣ) : ℚ) * (2 * C.s) = 0 := by linear_combination -h1
    rcases mul_eq_zero.mp h' with h'' | h''
    · exact absurd h'' hu
    · linarith
  simp only [hs] at h2
  have hr : C.r = 0 := by
    have h' : ((C.u⁻¹ : ℚˣ) : ℚ) ^ 2 * (3 * C.r) = 0 := by linear_combination -h2
    rcases mul_eq_zero.mp h' with h'' | h''
    · exact absurd h'' (pow_ne_zero 2 hu)
    · linarith
  simp only [hr] at h3
  have ht : C.t = 0 := by
    have h' : ((C.u⁻¹ : ℚˣ) : ℚ) ^ 3 * (2 * C.t) = 0 := by linear_combination -h3
    rcases mul_eq_zero.mp h' with h'' | h''
    · exact absurd h'' (pow_ne_zero 3 hu)
    · linarith
  simp only [hs, hr, ht] at h4 h6
  have h4' : a * (d' : ℚ) ^ 2 = ((C.u⁻¹ : ℚˣ) : ℚ) ^ 4 * (a * (d : ℚ) ^ 2) := by
    linear_combination h4
  have h6' : b * (d' : ℚ) ^ 3 = ((C.u⁻¹ : ℚˣ) : ℚ) ^ 6 * (b * (d : ℚ) ^ 3) := by
    linear_combination h6
  generalize ((C.u⁻¹ : ℚˣ) : ℚ) = v at h4' h6'
  have hsq : (d' : ℚ) ^ 2 = (v ^ 2 * d) ^ 2 := by
    by_cases ha : a = 0
    · have hb : b ≠ 0 := by
        rintro rfl
        apply hab
        rw [ha]
        ring
      have h6sq : ((d' : ℚ) ^ 2) ^ 3 = ((v ^ 2 * d) ^ 2) ^ 3 := by
        apply mul_left_cancel₀ (pow_ne_zero 2 hb)
        linear_combination (b * (d' : ℚ) ^ 3 + v ^ 6 * (b * (d : ℚ) ^ 3)) * h6'
      exact (pow_left_inj₀ (sq_nonneg _) (sq_nonneg _) (by norm_num)).mp h6sq
    · apply mul_left_cancel₀ ha
      linear_combination h4'
  have hfac : ((d' : ℚ) - v ^ 2 * d) * ((d' : ℚ) + v ^ 2 * d) = 0 := by
    linear_combination hsq
  rcases mul_eq_zero.mp hfac with h' | h'
  · left
    exact sq_rat_eq hd' hd v (by linear_combination h')
  · right
    exact sq_rat_eq hd' (sqf_neg hd) v (by push_cast; linear_combination h')

theorem main : Hypothesis → Result := by
  classical
  rintro ⟨S, hS⟩
  refine ⟨2 * S.card, ?_⟩
  intro a b hab T hT
  have hex : ∀ d : ℤ, ∃ E : WeierstrassCurve ℚ, d ∈ T →
      E ∈ S ∧ ∃ C : WeierstrassCurve.VariableChange ℚ, twist a b d = C • E := by
    intro d
    by_cases hd : d ∈ T
    · obtain ⟨hsq, hr⟩ := hT d hd
      obtain ⟨E, hE, C, hC⟩ :=
        hS _ (twist_isElliptic hab (Int.cast_ne_zero.mpr hsq.ne_zero)) hr
      exact ⟨E, fun _ => ⟨hE, C, hC⟩⟩
    · exact ⟨twist a b 0, fun h => absurd h hd⟩
  choose f hf using hex
  have himg : T.image f ⊆ S := by
    intro E hE
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hE
    exact (hf d hd).1
  refine (Finset.card_le_mul_card_image T 2 ?_).trans
    (Nat.mul_le_mul le_rfl (Finset.card_le_card himg))
  intro E _
  by_cases hne : ∃ d0 ∈ T, f d0 = E
  · obtain ⟨d0, hd0T, hd0E⟩ := hne
    obtain ⟨C0, hC0⟩ := (hf d0 hd0T).2
    rw [hd0E] at hC0
    refine (Finset.card_le_card (t := {d0, -d0}) ?_).trans
      ((Finset.card_insert_le _ _).trans (by simp))
    intro d hd
    rw [Finset.mem_filter] at hd
    obtain ⟨C1, hC1⟩ := (hf d hd.1).2
    rw [hd.2] at hC1
    have hrel : twist a b d = (C1 * C0⁻¹) • twist a b d0 := by
      rw [hC0, mul_smul, inv_smul_smul]
      exact hC1
    rcases twist_iso hab (hT d0 hd0T).1 (hT d hd.1).1 _ hrel with h | h
    · rw [h]; simp
    · rw [h]; simp
  · calc _ ≤ (∅ : Finset ℤ).card :=
          Finset.card_le_card (fun x hx =>
            absurd ⟨x, (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩ hne)
      _ ≤ 2 := by simp
