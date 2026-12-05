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
/-- Equilibrium pair density of a GL condensate: `max 0 (-α/β)`. -/
def eqDensity (α β : ℝ) : ℝ := max 0 (-α / β)

/-- Flux, in units of the flux quantum, of a vortex whose phase winding is in
    the electron condensate only, in the two-component London model with
    electron and proton condensates of pair densities `ne, np`:
    `(ne/me) / (ne/me + np/mp)`. -/
def fluxFraction (me mp ne np : ℝ) : ℝ := (ne / me) / (ne / me + np / mp)

/-- At megabar pressure and positive temperature, liquid metallic hydrogen has
    a unique GL ground state for each species, and its elementary
    electron-winding vortex carries a strictly fractional flux quantum. -/
def Result (w : World) : Prop :=
  ∃ P T : ℝ, 1e11 ≤ P ∧ 0 < T ∧ w.isLiquid P T ∧ w.isMetal P T ∧
    (∀ σ : ℝ, 0 ≤ σ → σ ≠ eqDensity (w.αe P T) (w.βe P T) →
      glFree (w.αe P T) (w.βe P T) (eqDensity (w.αe P T) (w.βe P T))
        < glFree (w.αe P T) (w.βe P T) σ) ∧
    (∀ σ : ℝ, 0 ≤ σ → σ ≠ eqDensity (w.αp P T) (w.βp P T) →
      glFree (w.αp P T) (w.βp P T) (eqDensity (w.αp P T) (w.βp P T))
        < glFree (w.αp P T) (w.βp P T) σ) ∧
    0 < fluxFraction w.me w.mp (eqDensity (w.αe P T) (w.βe P T))
          (eqDensity (w.αp P T) (w.βp P T)) ∧
    fluxFraction w.me w.mp (eqDensity (w.αe P T) (w.βe P T))
          (eqDensity (w.αp P T) (w.βp P T)) < 1

-- @@ Proof
lemma alpha_neg {α β : ℝ} (hb : 0 < β) (h : GLCondensed α β) : α < 0 := by
  by_contra hα
  push_neg at hα
  apply h
  intro σ hσ
  unfold glFree
  have h1 : 0 ≤ α * σ := mul_nonneg hα hσ
  have h2 : 0 ≤ β / 2 * σ ^ 2 := by positivity
  have h3 : α * 0 + β / 2 * (0:ℝ) ^ 2 = 0 := by ring
  linarith

lemma eqD_eq {α β : ℝ} (hα : α < 0) (hb : 0 < β) : eqDensity α β = -α / β :=
  max_eq_right (div_pos (by linarith) hb).le

lemma eqD_pos {α β : ℝ} (hα : α < 0) (hb : 0 < β) : 0 < eqDensity α β := by
  rw [eqD_eq hα hb]
  exact div_pos (by linarith) hb

lemma gl_sq (α β x σ : ℝ) (hx : β * x = -α) :
    glFree α β σ - glFree α β x = β / 2 * (σ - x) ^ 2 := by
  unfold glFree
  have h : α = -(β * x) := by linarith
  subst h
  ring

lemma eq_min {α β : ℝ} (hα : α < 0) (hb : 0 < β) (σ : ℝ)
    (hne : σ ≠ eqDensity α β) : glFree α β (eqDensity α β) < glFree α β σ := by
  rw [eqD_eq hα hb] at hne ⊢
  have hx : β * (-α / β) = -α := by field_simp
  have key := gl_sq α β (-α / β) σ hx
  have hs : 0 < (σ - -α / β) ^ 2 :=
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.mpr hne)))
  have := mul_pos (half_pos hb) hs
  linarith

lemma frac_bounds {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < a / (a + b) ∧ a / (a + b) < 1 :=
  ⟨div_pos ha (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨P, T, hP, hT, hL, hM, hce, hcp⟩
  have hbe := w.βe_pos P T
  have hbp := w.βp_pos P T
  have hae := alpha_neg hbe hce
  have hap := alpha_neg hbp hcp
  have hmp : 0 < w.mp := lt_trans w.me_pos w.me_lt_mp
  have ha : 0 < eqDensity (w.αe P T) (w.βe P T) / w.me := div_pos (eqD_pos hae hbe) w.me_pos
  have hb : 0 < eqDensity (w.αp P T) (w.βp P T) / w.mp := div_pos (eqD_pos hap hbp) hmp
  obtain ⟨h0, h1⟩ := frac_bounds ha hb
  exact ⟨P, T, hP, hT, hL, hM, fun σ _ hne => eq_min hae hbe σ hne,
    fun σ _ hne => eq_min hap hbp σ hne, h0, h1⟩

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨{ αe := fun _ _ => -1, βe := fun _ _ => 1,
            αp := fun _ _ => 1, βp := fun _ _ => 1,
            βe_pos := fun _ _ => one_pos, βp_pos := fun _ _ => one_pos,
            me := 1, mp := 1836, me_pos := one_pos, me_lt_mp := by norm_num,
            isLiquid := fun _ _ => True, isMetal := fun _ _ => True }, ?_⟩
  rintro ⟨P, T, -, -, -, -, -, -, -, h⟩
  have hp : eqDensity 1 1 = 0 := by
    unfold eqDensity
    rw [max_eq_left (by norm_num)]
  have he : eqDensity (-1) 1 = 1 := by
    unfold eqDensity
    rw [max_eq_right (by norm_num)]
    norm_num
  dsimp only at h
  unfold fluxFraction at h
  rw [hp, he] at h
  norm_num at h

lemma pos_of_frac {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h0 : 0 < a / (a + b))
    (h1 : a / (a + b) < 1) : 0 < a ∧ 0 < b := by
  have ha' : 0 < a := by
    rcases ha.lt_or_eq with h | h
    · exact h
    · rw [← h] at h0
      simp at h0
  refine ⟨ha', ?_⟩
  rcases hb.lt_or_eq with h | h
  · exact h
  · rw [← h, add_zero, div_self ha'.ne'] at h1
    exact absurd h1 (lt_irrefl 1)

lemma num_pos {x m : ℝ} (h : 0 < x / m) (hm : 0 < m) : 0 < x := by
  rcases div_pos_iff.mp h with ⟨hx, _⟩ | ⟨_, hm'⟩
  · exact hx
  · linarith

lemma alpha_neg_of_eqD {α β : ℝ} (hb : 0 < β) (h : 0 < eqDensity α β) : α < 0 := by
  unfold eqDensity at h
  rcases lt_max_iff.mp h with h' | h'
  · exact absurd h' (lt_irrefl 0)
  · rcases div_pos_iff.mp h' with ⟨h1, _⟩ | ⟨_, h2⟩
    · linarith
    · linarith

lemma condensed_of_neg {α β : ℝ} (hα : α < 0) (hb : 0 < β) : GLCondensed α β := by
  intro h
  have hxpos : 0 < -α / β := div_pos (by linarith) hb
  have h1 := h (-α / β) hxpos.le
  have hx : β * (-α / β) = -α := by field_simp
  have key := gl_sq α β (-α / β) 0 hx
  have hpos : 0 < β / 2 * (0 - -α / β) ^ 2 := by
    have hx2 : (0 - -α / β) ^ 2 = (-α / β) ^ 2 := by ring
    rw [hx2]
    exact mul_pos (half_pos hb) (pow_pos hxpos 2)
  linarith

theorem reverse : ∀ w : World, Result w → Hypothesis w := by
  rintro w ⟨P, T, hP, hT, hL, hM, -, -, h0, h1⟩
  have hmp : 0 < w.mp := lt_trans w.me_pos w.me_lt_mp
  have ha : 0 ≤ eqDensity (w.αe P T) (w.βe P T) / w.me :=
    div_nonneg (le_max_left _ _) w.me_pos.le
  have hb : 0 ≤ eqDensity (w.αp P T) (w.βp P T) / w.mp :=
    div_nonneg (le_max_left _ _) hmp.le
  obtain ⟨ha', hb'⟩ := pos_of_frac ha hb h0 h1
  exact ⟨P, T, hP, hT, hL, hM,
    condensed_of_neg (alpha_neg_of_eqD (w.βe_pos P T) (num_pos ha' w.me_pos)) (w.βe_pos P T),
    condensed_of_neg (alpha_neg_of_eqD (w.βp_pos P T) (num_pos hb' hmp)) (w.βp_pos P T)⟩
