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
/-- Equilibrium (free-energy minimising) superfluid density of a GL condensate. -/
def eqDensity (α β : ℝ) : ℝ := max 0 (-α / β)

/-- Fraction of the flux quantum carried by a vortex with 2π winding in the
    electron condensate only: the electron share of the total phase stiffness
    ρ/m of the two charged condensates. -/
def electronFluxFraction (w : World) (P T : ℝ) : ℝ :=
  (eqDensity (w.αe P T) (w.βe P T) / w.me) /
    (eqDensity (w.αe P T) (w.βe P T) / w.me + eqDensity (w.αp P T) (w.βp P T) / w.mp)

def Result (w : World) : Prop :=
  ∃ P T : ℝ, 1e11 ≤ P ∧ 0 < T ∧ w.isLiquid P T ∧ w.isMetal P T ∧
    0 < electronFluxFraction w P T ∧ electronFluxFraction w P T < 1

-- @@ Proof
lemma neg_of_condensed {α β : ℝ} (hβ : 0 < β) (h : GLCondensed α β) : α < 0 := by
  by_contra hα
  have hα' : 0 ≤ α := not_lt.mp hα
  apply h
  intro σ hσ
  unfold glFree
  have h1 : 0 ≤ α * σ := mul_nonneg hα' hσ
  have h2 : 0 ≤ β / 2 * σ ^ 2 := by positivity
  have h0 : α * 0 + β / 2 * (0:ℝ) ^ 2 = 0 := by ring
  linarith

lemma eqDensity_pos {α β : ℝ} (hβ : 0 < β) (hα : α < 0) : 0 < eqDensity α β :=
  lt_of_lt_of_le (div_pos (neg_pos.mpr hα) hβ) (le_max_right _ _)

lemma eqDensity_nonneg (α β : ℝ) : 0 ≤ eqDensity α β := le_max_left _ _

lemma neg_of_eqDensity_pos {α β : ℝ} (hβ : 0 < β) (h : 0 < eqDensity α β) : α < 0 := by
  unfold eqDensity at h
  have hx : 0 < -α / β := by
    by_contra hneg
    have h' : -α / β ≤ 0 := not_lt.mp hneg
    rw [max_eq_left h'] at h
    exact absurd h (lt_irrefl 0)
  have hm := mul_pos hx hβ
  have e : -α / β * β = -α := by field_simp
  linarith

lemma condensed_of_neg {α β : ℝ} (hβ : 0 < β) (hα : α < 0) : GLCondensed α β := by
  intro h
  have hσpos : 0 < -α / β := div_pos (neg_pos.mpr hα) hβ
  have h1 := h (-α / β) hσpos.le
  have hσ : β * (-α / β) = -α := by field_simp
  have key : glFree α β (-α / β) = α * (-α / β) / 2 := by
    unfold glFree
    have : β / 2 * (-α / β) ^ 2 = (β * (-α / β)) * (-α / β) / 2 := by ring
    rw [this, hσ]
    ring
  have h0 : glFree α β 0 = 0 := by unfold glFree; ring
  rw [key, h0] at h1
  nlinarith [mul_pos hσpos (neg_pos.mpr hα)]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨P, T, hP, hT, hL, hM, he, hp⟩
  have hmp : 0 < w.mp := lt_trans w.me_pos w.me_lt_mp
  have ha : 0 < eqDensity (w.αe P T) (w.βe P T) / w.me :=
    div_pos (eqDensity_pos (w.βe_pos P T) (neg_of_condensed (w.βe_pos P T) he)) w.me_pos
  have hb : 0 < eqDensity (w.αp P T) (w.βp P T) / w.mp :=
    div_pos (eqDensity_pos (w.βp_pos P T) (neg_of_condensed (w.βp_pos P T) hp)) hmp
  refine ⟨P, T, hP, hT, hL, hM, ?_, ?_⟩
  · unfold electronFluxFraction
    exact div_pos ha (add_pos ha hb)
  · unfold electronFluxFraction
    exact (div_lt_one (add_pos ha hb)).mpr (by linarith)

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨{ αe := fun _ _ => -1, βe := fun _ _ => 1,
            αp := fun _ _ => -1, βp := fun _ _ => 1,
            βe_pos := fun _ _ => one_pos, βp_pos := fun _ _ => one_pos,
            me := 1, mp := 1836, me_pos := one_pos, me_lt_mp := by norm_num,
            isLiquid := fun _ _ => False, isMetal := fun _ _ => True }, ?_⟩
  rintro ⟨P, T, _, _, h, _⟩
  exact h

theorem reverse : ∀ w : World, Result w → Hypothesis w := by
  rintro w ⟨P, T, hP, hT, hL, hM, hlo, hhi⟩
  have hρe : 0 < eqDensity (w.αe P T) (w.βe P T) := by
    rcases (eqDensity_nonneg (w.αe P T) (w.βe P T)).eq_or_lt with h0 | hpos
    · unfold electronFluxFraction at hlo
      rw [← h0, zero_div, zero_div] at hlo
      exact absurd hlo (lt_irrefl 0)
    · exact hpos
  have ha : 0 < eqDensity (w.αe P T) (w.βe P T) / w.me := div_pos hρe w.me_pos
  have hρp : 0 < eqDensity (w.αp P T) (w.βp P T) := by
    rcases (eqDensity_nonneg (w.αp P T) (w.βp P T)).eq_or_lt with h0 | hpos
    · unfold electronFluxFraction at hhi
      rw [← h0, zero_div, add_zero, div_self ha.ne'] at hhi
      exact absurd hhi (lt_irrefl 1)
    · exact hpos
  refine ⟨P, T, hP, hT, hL, hM, ?_, ?_⟩
  · exact condensed_of_neg (w.βe_pos P T) (neg_of_eqDensity_pos (w.βe_pos P T) hρe)
  · exact condensed_of_neg (w.βp_pos P T) (neg_of_eqDensity_pos (w.βp_pos P T) hρp)
