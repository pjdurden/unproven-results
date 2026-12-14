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
/-- Far-field supercurrent (up to a common positive factor) around a vortex with
    electron-pair phase winding `ne`, proton-pair phase winding `np`, enclosing
    flux `Φ` measured in units of the flux quantum h/2e. Electron pairs carry
    charge -2e, proton pairs +2e; each contributes its London stiffness ρ/m. -/
def farCurrent (me mp ρe ρp : ℝ) (ne np : ℤ) (Φ : ℝ) : ℝ :=
  ρp / mp * ((np : ℝ) - Φ) - ρe / me * ((ne : ℝ) + Φ)

def Result (w : World) : Prop :=
  ∃ P T : ℝ, 1e11 ≤ P ∧ 0 < T ∧ w.isLiquid P T ∧ w.isMetal P T ∧
    ∃ ρe ρp : ℝ, 0 < ρe ∧ 0 < ρp ∧
      (∀ σ : ℝ, 0 ≤ σ → glFree (w.αe P T) (w.βe P T) ρe ≤ glFree (w.αe P T) (w.βe P T) σ) ∧
      (∀ σ : ℝ, 0 ≤ σ → glFree (w.αp P T) (w.βp P T) ρp ≤ glFree (w.αp P T) (w.βp P T) σ) ∧
      ∃ Φe Φp : ℝ,
        (∀ Φ : ℝ, farCurrent w.me w.mp ρe ρp 1 0 Φ = 0 ↔ Φ = Φe) ∧
        (∀ Φ : ℝ, farCurrent w.me w.mp ρe ρp 0 1 Φ = 0 ↔ Φ = Φp) ∧
        (∀ k : ℤ, Φe ≠ k) ∧ (∀ k : ℤ, Φp ≠ k) ∧ Φp - Φe = 1

-- @@ Proof
lemma alpha_neg {α β : ℝ} (hβ : 0 < β) (h : GLCondensed α β) : α < 0 := by
  unfold GLCondensed at h
  by_contra hα
  push_neg at hα
  apply h
  intro σ hσ
  unfold glFree
  nlinarith [mul_nonneg hα hσ, mul_nonneg hβ.le (sq_nonneg σ)]

lemma gl_min_exists {α β : ℝ} (hα : α < 0) (hβ : 0 < β) :
    ∃ ρ, 0 < ρ ∧ ∀ σ : ℝ, 0 ≤ σ → glFree α β ρ ≤ glFree α β σ := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = -α / β := ⟨_, rfl⟩
  have hβ0 : β ≠ 0 := hβ.ne'
  have key : β * r = -α := by
    rw [hr]
    first
      | (field_simp; done)
      | (field_simp; ring)
      | exact mul_div_cancel₀ (-α) hβ0
  have hα' : α = -(β * r) := by linarith
  have hrpos : 0 < r := by
    rw [hr]
    exact div_pos (neg_pos.mpr hα) hβ
  refine ⟨r, hrpos, ?_⟩
  intro σ _
  unfold glFree
  rw [hα']
  nlinarith [mul_nonneg hβ.le (sq_nonneg (σ - r))]

lemma pos_min_condensed {α β ρ : ℝ} (hβ : 0 < β) (hρ : 0 < ρ)
    (hmin : ∀ σ : ℝ, 0 ≤ σ → glFree α β ρ ≤ glFree α β σ) : GLCondensed α β := by
  unfold GLCondensed
  intro h
  have h1 := h ρ hρ.le
  have h2 := hmin (ρ / 2) (by positivity)
  have h3 := hmin 0 le_rfl
  unfold glFree at h1 h2 h3
  nlinarith [mul_pos hβ (pow_pos hρ 2)]

lemma not_int_of_neg {x : ℝ} (h0 : x < 0) (h1 : -1 < x) : ∀ k : ℤ, x ≠ k := by
  intro k hk
  rw [hk] at h0 h1
  have a : k < 0 := by exact_mod_cast h0
  have b : -1 < k := by exact_mod_cast h1
  omega

lemma not_int_of_pos {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : ∀ k : ℤ, x ≠ k := by
  intro k hk
  rw [hk] at h0 h1
  have a : 0 < k := by exact_mod_cast h0
  have b : k < 1 := by exact_mod_cast h1
  omega

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨P, T, hP, hT, hL, hM, hce, hcp⟩
  have hβe := w.βe_pos P T
  have hβp := w.βp_pos P T
  have hαe := alpha_neg hβe hce
  have hαp := alpha_neg hβp hcp
  obtain ⟨ρe, hρe, hmine⟩ := gl_min_exists hαe hβe
  obtain ⟨ρp, hρp, hminp⟩ := gl_min_exists hαp hβp
  have ha : 0 < ρe / w.me := div_pos hρe w.me_pos
  have hmp : 0 < w.mp := lt_trans w.me_pos w.me_lt_mp
  have hb : 0 < ρp / w.mp := div_pos hρp hmp
  have hs : 0 < ρe / w.me + ρp / w.mp := add_pos ha hb
  refine ⟨P, T, hP, hT, hL, hM, ρe, ρp, hρe, hρp, hmine, hminp,
    -(ρe / w.me) / (ρe / w.me + ρp / w.mp), (ρp / w.mp) / (ρe / w.me + ρp / w.mp),
    ?_, ?_, ?_, ?_, ?_⟩
  · intro Φ
    rw [eq_div_iff hs.ne']
    unfold farCurrent
    push_cast
    constructor <;> intro h <;> linear_combination -h
  · intro Φ
    rw [eq_div_iff hs.ne']
    unfold farCurrent
    push_cast
    constructor <;> intro h <;> linear_combination -h
  · apply not_int_of_neg
    · exact div_neg_of_neg_of_pos (neg_lt_zero.mpr ha) hs
    · first
        | (rw [lt_div_iff₀ hs]; linarith)
        | (rw [lt_div_iff hs]; linarith)
  · apply not_int_of_pos
    · exact div_pos hb hs
    · rw [div_lt_one hs]
      linarith
  · rw [div_sub_div_same, div_eq_one_iff_eq hs.ne']
    ring

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨{ αe := fun _ _ => -1, βe := fun _ _ => 1,
            αp := fun _ _ => -1, βp := fun _ _ => 1,
            βe_pos := fun _ _ => one_pos, βp_pos := fun _ _ => one_pos,
            me := 1, mp := 1836, me_pos := one_pos, me_lt_mp := by norm_num,
            isLiquid := fun _ _ => False, isMetal := fun _ _ => True }, ?_⟩
  rintro ⟨P, T, _, _, h, _⟩
  exact h

theorem reverse : ∀ w : World, Result w → Hypothesis w := by
  rintro w ⟨P, T, hP, hT, hL, hM, ρe, ρp, hρe, hρp, he, hp, _⟩
  exact ⟨P, T, hP, hT, hL, hM, pos_min_condensed (w.βe_pos P T) hρe he,
    pos_min_condensed (w.βp_pos P T) hρp hp⟩
