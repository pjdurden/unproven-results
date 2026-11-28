-- @@ Hyp
/-- Homogeneous Ginzburg–Landau free-energy density of one condensate with
    superfluid density `ρ = |ψ|² ≥ 0`: `f(ρ) = α ρ + (β/2) ρ²`. -/
def glFree (α β ρ : ℝ) : ℝ := α * ρ + β / 2 * ρ ^ 2

/-- A species is condensed (has a nonzero order parameter in equilibrium) when the
    uncondensed state `ρ = 0` does not minimise its GL free energy on `ρ ≥ 0`. -/
def GLCondensed (α β : ℝ) : Prop :=
  ¬ ∀ σ : ℝ, 0 ≤ σ → glFree α β 0 ≤ glFree α β σ

/-- A model of dense hydrogen as a function of pressure `P` (Pa) and temperature `T` (K).
    There are two charged species: electrons (charge −e, mass `me`) and protons
    (charge +e, mass `mp`). Each can form a Cooper-pair condensate, described by
    Ginzburg–Landau coefficients that depend on the thermodynamic state (in the
    Babaev–Sudbø–Ashcroft model the two condensates couple only through the
    shared gauge field, so their homogeneous free energies are separate).
    Whether the protons form a liquid (no crystalline order) and whether the
    system is metallic are left free. -/
structure World : Type where
  αe : ℝ → ℝ → ℝ
  βe : ℝ → ℝ → ℝ
  αp : ℝ → ℝ → ℝ
  βp : ℝ → ℝ → ℝ
  βe_pos : ∀ P T, 0 < βe P T
  βp_pos : ∀ P T, 0 < βp P T
  me : ℝ
  mp : ℝ
  me_pos : 0 < me
  me_lt_mp : me < mp
  isLiquid : ℝ → ℝ → Prop
  isMetal : ℝ → ℝ → Prop

/-- The claim: at megabar pressure (≥ 1 Mbar = 10¹¹ Pa) and some positive
    temperature, hydrogen is a metallic liquid in which electrons and protons
    are both condensed at once. That is a two-component quantum liquid that is
    both a superconductor and a superfluid. -/
def Hypothesis (w : World) : Prop :=
  ∃ P T : ℝ, 1e11 ≤ P ∧ 0 < T ∧ w.isLiquid P T ∧ w.isMetal P T ∧
    GLCondensed (w.αe P T) (w.βe P T) ∧ GLCondensed (w.αp P T) (w.βp P T)

theorem sat : ∃ w, Hypothesis w := by
  refine ⟨{ αe := fun _ _ => -1, βe := fun _ _ => 1,
            αp := fun _ _ => -1, βp := fun _ _ => 1,
            βe_pos := fun _ _ => one_pos, βp_pos := fun _ _ => one_pos,
            me := 1, mp := 1836, me_pos := one_pos, me_lt_mp := by norm_num,
            isLiquid := fun _ _ => True, isMetal := fun _ _ => True },
          1e11, 1, le_refl _, one_pos, trivial, trivial, ?_, ?_⟩ <;>
  · intro h
    have := h 1 (by norm_num)
    simp [glFree] at this
    norm_num at this

theorem notAlways : ∃ w, ¬ Hypothesis w := by
  refine ⟨{ αe := fun _ _ => -1, βe := fun _ _ => 1,
            αp := fun _ _ => -1, βp := fun _ _ => 1,
            βe_pos := fun _ _ => one_pos, βp_pos := fun _ _ => one_pos,
            me := 1, mp := 1836, me_pos := one_pos, me_lt_mp := by norm_num,
            isLiquid := fun _ _ => False, isMetal := fun _ _ => True }, ?_⟩
  rintro ⟨P, T, _, _, h, _⟩
  exact h

-- @@ Stmt
/-- Equilibrium condensate density: the minimiser of `glFree α β` on `ρ ≥ 0`. -/
def eqDensity (α β : ℝ) : ℝ := max 0 (-α / β)

/-- Fraction of a flux quantum carried by a vortex winding only the electron
    condensate, in a two-component condensate of opposite unit charges with
    densities `ρe, ρp` and masses `me, mp`. -/
def fluxFraction (ρe me ρp mp : ℝ) : ℝ := (ρe / me) / (ρe / me + ρp / mp)

/-- There is a megabar, positive-temperature metallic liquid state in which an
    electron-only vortex carries a strictly fractional flux quantum. -/
def Result (w : World) : Prop :=
  ∃ P T : ℝ, 1e11 ≤ P ∧ 0 < T ∧ w.isLiquid P T ∧ w.isMetal P T ∧
    0 < fluxFraction (eqDensity (w.αe P T) (w.βe P T)) w.me
          (eqDensity (w.αp P T) (w.βp P T)) w.mp ∧
    fluxFraction (eqDensity (w.αe P T) (w.βe P T)) w.me
          (eqDensity (w.αp P T) (w.βp P T)) w.mp < 1

-- @@ Proof
lemma beta_mul_ratio (α β : ℝ) (hβ : 0 < β) : β * (-α / β) = -α := by
  have hβ0 : β ≠ 0 := hβ.ne'
  field_simp

lemma eqDensity_nonneg (α β : ℝ) : 0 ≤ eqDensity α β := le_max_left 0 _

lemma glFree_min (α β σ : ℝ) (hβ : 0 < β) (hσ : 0 ≤ σ) :
    glFree α β (eqDensity α β) ≤ glFree α β σ := by
  unfold eqDensity
  rcases le_or_gt 0 α with hα | hα
  · have h1 : -α / β ≤ 0 := by
      rw [neg_div]; exact neg_nonpos.mpr (div_nonneg hα hβ.le)
    rw [max_eq_left h1]
    unfold glFree
    nlinarith [mul_nonneg hα hσ, mul_nonneg hβ.le (sq_nonneg σ)]
  · have h1 : 0 ≤ -α / β := div_nonneg (by linarith) hβ.le
    rw [max_eq_right h1]
    have hβr := beta_mul_ratio α β hβ
    obtain ⟨r, hr⟩ : ∃ r, r = -α / β := ⟨_, rfl⟩
    rw [← hr] at hβr ⊢
    have hα' : α = -(β * r) := by linarith
    unfold glFree
    rw [hα']
    nlinarith [mul_nonneg hβ.le (sq_nonneg (σ - r))]

lemma condensed_iff (α β : ℝ) (hβ : 0 < β) : GLCondensed α β ↔ α < 0 := by
  unfold GLCondensed
  constructor
  · intro h
    by_contra hα0
    have hα : 0 ≤ α := not_lt.mp hα0
    apply h
    intro σ hσ
    unfold glFree
    nlinarith [mul_nonneg hα hσ, mul_nonneg hβ.le (sq_nonneg σ)]
  · intro hα h
    have hβr := beta_mul_ratio α β hβ
    have hpos0 : 0 < -α / β := div_pos (by linarith) hβ
    obtain ⟨r, hr⟩ : ∃ r, r = -α / β := ⟨_, rfl⟩
    rw [← hr] at hβr hpos0
    have h1 := h r hpos0.le
    unfold glFree at h1
    have hα' : α = -(β * r) := by linarith
    rw [hα'] at h1
    nlinarith [mul_pos hβ (mul_pos hpos0 hpos0)]

lemma eqDensity_pos_iff (α β : ℝ) (hβ : 0 < β) : 0 < eqDensity α β ↔ α < 0 := by
  unfold eqDensity
  constructor
  · intro h
    by_contra hα0
    have hα : 0 ≤ α := not_lt.mp hα0
    have h1 : -α / β ≤ 0 := by
      rw [neg_div]; exact neg_nonpos.mpr (div_nonneg hα hβ.le)
    rw [max_eq_left h1] at h
    exact lt_irrefl _ h
  · intro hα
    exact lt_max_iff.mpr (Or.inr (div_pos (by linarith) hβ))

lemma frac_iff (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (0 < a / (a + b) ∧ a / (a + b) < 1) ↔ (0 < a ∧ 0 < b) := by
  constructor
  · rintro ⟨h1, h2⟩
    have hab : 0 < a + b := by
      rcases (add_nonneg ha hb).lt_or_eq with h | h
      · exact h
      · rw [← h, div_zero] at h1; exact absurd h1 (lt_irrefl 0)
    rw [div_lt_one hab] at h2
    have hapos : 0 < a := by
      rcases ha.lt_or_eq with h | h
      · exact h
      · rw [← h, zero_div] at h1; exact absurd h1 (lt_irrefl 0)
    exact ⟨hapos, by linarith⟩
  · rintro ⟨ha', hb'⟩
    have hab : 0 < a + b := by linarith
    exact ⟨div_pos ha' hab, (div_lt_one hab).mpr (by linarith)⟩

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  unfold Hypothesis at h
  obtain ⟨P, T, hP, hT, hL, hM, he, hp⟩ := h
  unfold Result
  refine ⟨P, T, hP, hT, hL, hM, ?_⟩
  unfold fluxFraction
  have he' := (eqDensity_pos_iff _ _ (w.βe_pos P T)).mpr
    ((condensed_iff _ _ (w.βe_pos P T)).mp he)
  have hp' := (eqDensity_pos_iff _ _ (w.βp_pos P T)).mpr
    ((condensed_iff _ _ (w.βp_pos P T)).mp hp)
  have hmp : 0 < w.mp := lt_trans w.me_pos w.me_lt_mp
  exact (frac_iff _ _ (div_nonneg (eqDensity_nonneg _ _) w.me_pos.le)
    (div_nonneg (eqDensity_nonneg _ _) hmp.le)).mpr
    ⟨div_pos he' w.me_pos, div_pos hp' hmp⟩

theorem reverse : ∀ w : World, Result w → Hypothesis w := by
  intro w h
  unfold Result at h
  obtain ⟨P, T, hP, hT, hL, hM, hf⟩ := h
  unfold fluxFraction at hf
  have hmp : 0 < w.mp := lt_trans w.me_pos w.me_lt_mp
  obtain ⟨ha, hb⟩ := (frac_iff _ _ (div_nonneg (eqDensity_nonneg _ _) w.me_pos.le)
    (div_nonneg (eqDensity_nonneg _ _) hmp.le)).mp hf
  have he : 0 < eqDensity (w.αe P T) (w.βe P T) := by
    rcases (eqDensity_nonneg (w.αe P T) (w.βe P T)).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_div] at ha; exact absurd ha (lt_irrefl 0)
  have hp : 0 < eqDensity (w.αp P T) (w.βp P T) := by
    rcases (eqDensity_nonneg (w.αp P T) (w.βp P T)).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_div] at hb; exact absurd hb (lt_irrefl 0)
  unfold Hypothesis
  exact ⟨P, T, hP, hT, hL, hM,
    (condensed_iff _ _ (w.βe_pos P T)).mpr ((eqDensity_pos_iff _ _ (w.βe_pos P T)).mp he),
    (condensed_iff _ _ (w.βp_pos P T)).mpr ((eqDensity_pos_iff _ _ (w.βp_pos P T)).mp hp)⟩

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨{ αe := fun _ _ => -1, βe := fun _ _ => 1,
            αp := fun _ _ => 1, βp := fun _ _ => 1,
            βe_pos := fun _ _ => one_pos, βp_pos := fun _ _ => one_pos,
            me := 1, mp := 1836, me_pos := one_pos, me_lt_mp := by norm_num,
            isLiquid := fun _ _ => True, isMetal := fun _ _ => True }, ?_⟩
  intro h
  have hH := reverse _ h
  unfold Hypothesis at hH
  obtain ⟨P, T, _, _, _, _, _, hp⟩ := hH
  have h1 : (1 : ℝ) < 0 := (condensed_iff 1 1 one_pos).mp hp
  linarith
