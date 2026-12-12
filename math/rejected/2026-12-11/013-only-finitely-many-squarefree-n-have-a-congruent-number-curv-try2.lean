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
/-- The congruent number curve `y^2 = x^3 - n^2 x` over `ℚ`. -/
def congruentCurve (n : ℕ) : WeierstrassCurve ℚ :=
  ⟨0, 0, 0, -((n : ℚ) ^ 2), 0⟩

/-- Only finitely many squarefree `n` have a congruent number curve of rank above 21. -/
def Result : Prop :=
  Set.Finite {n : ℕ | Squarefree n ∧ (21 : Cardinal) < mwRank (congruentCurve n)}

-- @@ Proof
lemma cc_a₁ (n : ℕ) : (congruentCurve n).a₁ = 0 := rfl
lemma cc_a₂ (n : ℕ) : (congruentCurve n).a₂ = 0 := rfl
lemma cc_a₃ (n : ℕ) : (congruentCurve n).a₃ = 0 := rfl
lemma cc_a₄ (n : ℕ) : (congruentCurve n).a₄ = -((n : ℚ) ^ 2) := rfl
lemma cc_a₆ (n : ℕ) : (congruentCurve n).a₆ = 0 := rfl

lemma cc_Δ (n : ℕ) : (congruentCurve n).Δ = 64 * (n : ℚ) ^ 6 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, cc_a₁, cc_a₂, cc_a₃, cc_a₄, cc_a₆]
  ring

lemma cc_elliptic {n : ℕ} (hn : n ≠ 0) : (congruentCurve n).IsElliptic :=
  ⟨by
    rw [cc_Δ]
    have h : (n : ℚ) ≠ 0 := by exact_mod_cast hn
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero (by norm_num) (pow_ne_zero _ h))⟩

lemma sq_root_eq {x y : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 = y ^ 2) : x = y := by
  have h' : (x - y) * (x + y) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h' with h1 | h1
  · linarith
  · linarith

lemma natAbs_sq_rat (z : ℤ) : ((z.natAbs : ℕ) : ℚ) ^ 2 = (z : ℚ) ^ 2 := by
  have h := congrArg (fun q : ℤ => (q : ℚ)) (Int.natAbs_sq z)
  first
    | (simp only [Int.cast_pow, Int.cast_natCast] at h; exact h)
    | (push_cast at h; exact h)
    | (exact_mod_cast h)
    | (rw [Nat.cast_natAbs, sq_abs]; push_cast; ring)

lemma nat_eq_of_sq {m n : ℕ} (hm : Squarefree m) (hn : Squarefree n) (w : ℚ)
    (h : (m : ℚ) = n * w ^ 2) : m = n := by
  have hw : w = (w.num : ℚ) / (w.den : ℚ) := (Rat.num_div_den w).symm
  have hb0 : (w.den : ℚ) ≠ 0 := by exact_mod_cast w.den_nz
  have e : w * (w.den : ℚ) = (w.num : ℚ) := by
    rw [eq_div_iff hb0] at hw
    exact hw
  have hA : ((w.num.natAbs : ℕ) : ℚ) ^ 2 = (w.num : ℚ) ^ 2 := natAbs_sq_rat w.num
  have hQ : (m : ℚ) * (w.den : ℚ) ^ 2 = (n : ℚ) * ((w.num.natAbs : ℕ) : ℚ) ^ 2 := by
    linear_combination (w.den : ℚ) ^ 2 * h - (n : ℚ) * hA
      + (n : ℚ) * (w * (w.den : ℚ) + (w.num : ℚ)) * e
  have hN : m * w.den ^ 2 = n * w.num.natAbs ^ 2 := by exact_mod_cast hQ
  have hc : Nat.Coprime w.num.natAbs w.den := w.reduced
  have h1 : w.num.natAbs ^ 2 ∣ m * w.den ^ 2 := ⟨n, hN.trans (mul_comm _ _)⟩
  have h2 : w.num.natAbs ^ 2 ∣ m := (Nat.Coprime.pow 2 2 hc).dvd_of_dvd_mul_right h1
  have hA1 : w.num.natAbs = 1 :=
    Nat.isUnit_iff.mp (hm _ (by rw [← pow_two]; exact h2))
  have h3 : w.den ^ 2 ∣ n * w.num.natAbs ^ 2 := ⟨m, hN.symm.trans (mul_comm _ _)⟩
  have h4 : w.den ^ 2 ∣ n := (Nat.Coprime.pow 2 2 hc.symm).dvd_of_dvd_mul_right h3
  have hb1 : w.den = 1 :=
    Nat.isUnit_iff.mp (hn _ (by rw [← pow_two]; exact h4))
  rw [hA1, hb1] at hN
  simpa using hN

lemma key {m n : ℕ} (hm : Squarefree m) (hn : Squarefree n)
    (D : WeierstrassCurve.VariableChange ℚ)
    (hD : congruentCurve m = D • congruentCurve n) : m = n := by
  have h1 := congrArg WeierstrassCurve.a₁ hD
  have h2 := congrArg WeierstrassCurve.a₂ hD
  have h3 := congrArg WeierstrassCurve.a₃ hD
  have h4 := congrArg WeierstrassCurve.a₄ hD
  simp only [WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
    WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
    cc_a₁, cc_a₂, cc_a₃, cc_a₄] at h1 h2 h3 h4
  have hs : D.s = 0 := by
    have := (mul_eq_zero.mp h1.symm).resolve_left (by simp)
    linear_combination this / 2
  have hr : D.r = 0 := by
    have := (mul_eq_zero.mp h2.symm).resolve_left (by simp)
    simp only [hs] at this
    linear_combination this / 3
  have ht : D.t = 0 := by
    have := (mul_eq_zero.mp h3.symm).resolve_left (by simp)
    simp only [hr] at this
    linear_combination this / 2
  have hw : (m : ℚ) ^ 2 = ((n : ℚ) * ((D.u⁻¹ : ℚˣ) : ℚ) ^ 2) ^ 2 := by
    simp only [hs, hr, ht] at h4
    linear_combination -h4
  have hmn := sq_root_eq (by positivity) (by positivity) hw
  exact nat_eq_of_sq hm hn _ hmn

theorem main : Hypothesis → Result := by
  rintro ⟨S, hS⟩
  have hsub : {n : ℕ | Squarefree n ∧ (21 : Cardinal) < mwRank (congruentCurve n)} ⊆
      ⋃ E ∈ (S : Set (WeierstrassCurve ℚ)),
        {n : ℕ | Squarefree n ∧
          ∃ C : WeierstrassCurve.VariableChange ℚ, congruentCurve n = C • E} := by
    rintro n ⟨hsq, hrk⟩
    obtain ⟨E, hE, C, hC⟩ := hS (congruentCurve n) (cc_elliptic hsq.ne_zero) hrk
    exact Set.mem_biUnion (Finset.mem_coe.mpr hE) ⟨hsq, C, hC⟩
  refine Set.Finite.subset (Set.Finite.biUnion S.finite_toSet fun E _ => ?_) hsub
  apply Set.Subsingleton.finite
  rintro x ⟨hx, C, hC⟩ y ⟨hy, C', hC'⟩
  have hE : E = C⁻¹ • congruentCurve x := by
    rw [hC, inv_smul_smul]
  have hyx : congruentCurve y = (C' * C⁻¹) • congruentCurve x := by
    rw [hC', hE, smul_smul]
  exact (key hy hx _ hyx).symm
