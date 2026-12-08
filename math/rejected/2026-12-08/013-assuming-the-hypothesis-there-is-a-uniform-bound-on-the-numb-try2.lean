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
/-- The quadratic twist of `W` by `d`, as the short Weierstrass model
`y^2 = x^3 - 27 d^2 c₄ x - 54 d^3 c₆` (for `d = 1` this is a model of `W` itself). -/
def qtwist (W : WeierstrassCurve ℚ) (d : ℤ) : WeierstrassCurve ℚ :=
  { a₁ := 0, a₂ := 0, a₃ := 0,
    a₄ := -27 * (d : ℚ) ^ 2 * W.c₄,
    a₆ := -54 * (d : ℚ) ^ 3 * W.c₆ }

/-- There is a uniform constant `N` such that every elliptic curve over `ℚ` has at most `N`
quadratic twists by squarefree integers whose rank exceeds 21. -/
def Result : Prop :=
  ∃ N : ℕ, ∀ W : WeierstrassCurve ℚ, W.IsElliptic →
    ∀ s : Finset ℤ, (∀ d ∈ s, Squarefree d ∧ (21 : Cardinal) < mwRank (qtwist W d)) →
      s.card ≤ N

-- @@ Proof
lemma qtwist_c₄ (W : WeierstrassCurve ℚ) (d : ℤ) :
    (qtwist W d).c₄ = 1296 * (d : ℚ) ^ 2 * W.c₄ := by
  simp only [qtwist, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  ring

lemma qtwist_c₆ (W : WeierstrassCurve ℚ) (d : ℤ) :
    (qtwist W d).c₆ = 46656 * (d : ℚ) ^ 3 * W.c₆ := by
  simp only [qtwist, WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆]
  ring

lemma qtwist_Δ (W : WeierstrassCurve ℚ) (d : ℤ) :
    (qtwist W d).Δ = 6 ^ 12 * (d : ℚ) ^ 6 * W.Δ := by
  have h1 := (qtwist W d).c_relation
  have h2 := W.c_relation
  rw [qtwist_c₄, qtwist_c₆] at h1
  linear_combination (1 / 1728 : ℚ) * h1 - (6 ^ 12 * (d : ℚ) ^ 6 / 1728) * h2

lemma qtwist_isElliptic (W : WeierstrassCurve ℚ) (hW : W.IsElliptic) {d : ℤ} (hd : d ≠ 0) :
    (qtwist W d).IsElliptic := by
  refine ⟨?_⟩
  rw [qtwist_Δ]
  exact isUnit_iff_ne_zero.mpr
    (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (Int.cast_ne_zero.mpr hd)))
      hW.1.ne_zero)

lemma sqfree_eq {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) (w : ℚ)
    (h : (a : ℚ) = w ^ 2 * b) : a = b := by
  have ha0 : a ≠ 0 := ha.ne_zero
  have hsq : IsSquare (a * b) := by
    have h1 : ((a * b : ℕ) : ℚ) = (w * b) * (w * b) := by
      push_cast
      rw [h]
      ring
    have h2 : IsSquare ((a * b : ℕ) : ℚ) := ⟨w * b, h1⟩
    first
      | exact Rat.isSquare_natCast_iff.mp h2
      | exact isSquare_natCast_iff.mp h2
  obtain ⟨m, hm⟩ := hsq
  have hdvd : a ∣ m := by
    have : a ∣ m ^ 2 := ⟨b, by rw [sq, ← hm]⟩
    exact (Squarefree.dvd_pow_iff_dvd ha two_ne_zero).mp this
  obtain ⟨k, rfl⟩ := hdvd
  have hb' : b = a * (k * k) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero ha0)
    rw [hm]
    ring
  have hk : IsUnit k := hb k ⟨a, by rw [hb']; ring⟩
  rw [Nat.isUnit_iff] at hk
  rw [hb', hk]
  ring

lemma natAbs_eq_of_iso (W : WeierstrassCurve ℚ) (hW : W.IsElliptic) {d d' : ℤ}
    (hd : Squarefree d) (hd' : Squarefree d') (C : WeierstrassCurve.VariableChange ℚ)
    (h : qtwist W d = C • qtwist W d') : d.natAbs = d'.natAbs := by
  have h4 := congrArg WeierstrassCurve.c₄ h
  have h6 := congrArg WeierstrassCurve.c₆ h
  first
    | rw [WeierstrassCurve.variableChange_c₄] at h4
    | rw [WeierstrassCurve.VariableChange.variableChange_c₄] at h4
  first
    | rw [WeierstrassCurve.variableChange_c₆] at h6
    | rw [WeierstrassCurve.VariableChange.variableChange_c₆] at h6
  simp only [qtwist_c₄] at h4
  simp only [qtwist_c₆] at h6
  obtain ⟨v, hv4, hv6⟩ : ∃ v : ℚ,
      1296 * (d : ℚ) ^ 2 * W.c₄ = v ^ 4 * (1296 * (d' : ℚ) ^ 2 * W.c₄) ∧
      46656 * (d : ℚ) ^ 3 * W.c₆ = v ^ 6 * (46656 * (d' : ℚ) ^ 3 * W.c₆) := ⟨_, h4, h6⟩
  have hΔ : W.Δ ≠ 0 := hW.1.ne_zero
  have hsq : (d : ℚ) ^ 2 = (v ^ 2 * d') ^ 2 := by
    by_cases hc4 : W.c₄ = 0
    · have hc6 : W.c₆ ≠ 0 := by
        intro hc6
        apply hΔ
        have hr := W.c_relation
        rw [hc4, hc6] at hr
        linear_combination hr / 1728
      have h3 : (d : ℚ) ^ 3 = (v ^ 2 * d') ^ 3 := by
        have h0 : ((d : ℚ) ^ 3 - (v ^ 2 * d') ^ 3) * (46656 * W.c₆) = 0 := by
          linear_combination hv6
        have h00 := (mul_eq_zero.mp h0).resolve_right (mul_ne_zero (by norm_num) hc6)
        linear_combination h00
      have hodd : Odd (3 : ℕ) := ⟨1, by norm_num⟩
      have hd1 : (d : ℚ) = v ^ 2 * d' := by
        first
          | exact (hodd.pow_inj).mp h3
          | exact (Odd.pow_left_injective hodd) h3
          | exact (Odd.pow_injective hodd) h3
      rw [hd1]
    · have h0 : ((d : ℚ) ^ 2 - (v ^ 2 * d') ^ 2) * (1296 * W.c₄) = 0 := by
        linear_combination hv4
      have h00 := (mul_eq_zero.mp h0).resolve_right (mul_ne_zero (by norm_num) hc4)
      linear_combination h00
  have habs : |(d : ℚ)| = v ^ 2 * |(d' : ℚ)| := by
    rw [(sq_eq_sq_iff_abs_eq_abs _ _).mp hsq, abs_mul, abs_of_nonneg (sq_nonneg v)]
  have hcast : ∀ n : ℤ, ((n.natAbs : ℕ) : ℚ) = |(n : ℚ)| := by
    intro n
    first
      | exact Int.cast_natAbs n
      | simp
      | rw [Nat.cast_natAbs, Int.cast_abs]
  have h1 : Squarefree d.natAbs := by
    first
      | exact Int.squarefree_natAbs.mpr hd
      | exact squarefree_natAbs.mpr hd
  have h2 : Squarefree d'.natAbs := by
    first
      | exact Int.squarefree_natAbs.mpr hd'
      | exact squarefree_natAbs.mpr hd'
  apply sqfree_eq h1 h2 v
  rw [hcast, hcast]
  exact habs

theorem main : Hypothesis → Result := by
  rintro ⟨S, hS⟩
  refine ⟨S.card * 2, ?_⟩
  intro W hW s hs
  classical
  have key : ∀ d ∈ s, ∃ E ∈ S, ∃ C : WeierstrassCurve.VariableChange ℚ,
      qtwist W d = C • E := by
    intro d hd
    obtain ⟨hsq, hr⟩ := hs d hd
    exact hS _ (qtwist_isElliptic W hW hsq.ne_zero) hr
  let f : ℤ → WeierstrassCurve ℚ := fun d => if h : d ∈ s then Classical.choose (key d h) else W
  have hf : ∀ d ∈ s, f d ∈ S ∧ ∃ C : WeierstrassCurve.VariableChange ℚ,
      qtwist W d = C • f d := by
    intro d hd
    have hfd : f d = Classical.choose (key d hd) := dif_pos hd
    rw [hfd]
    exact Classical.choose_spec (key d hd)
  have hcard : s.card ≤ (S ×ˢ (Finset.univ : Finset Bool)).card := by
    apply Finset.card_le_card_of_injOn (fun d => (f d, decide (0 < d)))
    · intro d hd
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, and_true]
      exact (hf d hd).1
    · intro d hd d' hd' hdd
      simp only [Prod.mk.injEq] at hdd
      obtain ⟨hfe, hsign⟩ := hdd
      obtain ⟨_, C, hC⟩ := hf d hd
      obtain ⟨_, C', hC'⟩ := hf d' hd'
      have hiso : qtwist W d = (C * C'⁻¹) • qtwist W d' := by
        rw [hC', ← mul_smul, mul_assoc, inv_mul_cancel, mul_one, hC, hfe]
      have habs := natAbs_eq_of_iso W hW (hs d hd).1 (hs d' hd').1 _ hiso
      have hd0' : d' ≠ 0 := (hs d' hd').1.ne_zero
      have hs1 : 0 < d → 0 < d' := fun h =>
        of_decide_eq_true (by rw [← hsign]; exact decide_eq_true h)
      have hs2 : 0 < d' → 0 < d := fun h =>
        of_decide_eq_true (by rw [hsign]; exact decide_eq_true h)
      rcases Int.natAbs_eq_natAbs_iff.mp habs with h | h
      · exact h
      · exfalso
        rcases lt_or_gt_of_ne hd0' with h3 | h3
        · have h4 : 0 < d := by omega
          have h5 := hs1 h4
          omega
        · have h5 := hs2 h3
          omega
  calc s.card ≤ (S ×ˢ (Finset.univ : Finset Bool)).card := hcard
    _ = S.card * 2 := by rw [Finset.card_product, Finset.card_univ, Fintype.card_bool]
