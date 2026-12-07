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
/-- `ρ` is an equilibrium (ground-state) superfluid density for GL coefficients `α, β`. -/
def IsGLGround (α β ρ : ℝ) : Prop :=
  0 ≤ ρ ∧ ∀ σ : ℝ, 0 ≤ σ → glFree α β ρ ≤ glFree α β σ

/-- Fraction of the flux quantum carried by a vortex winding only the electron
    condensate in a two-component charged condensate with shared gauge field. -/
def fluxFraction (me mp ρe ρp : ℝ) : ℝ := (ρe / me) / (ρe / me + ρp / mp)

def Result (w : World) : Prop :=
  ∃ P T : ℝ, 1e11 ≤ P ∧ 0 < T ∧ w.isLiquid P T ∧ w.isMetal P T ∧
    ∃ ρe ρp : ℝ, IsGLGround (w.αe P T) (w.βe P T) ρe ∧
      IsGLGround (w.αp P T) (w.βp P T) ρp ∧
      0 < fluxFraction w.me w.mp ρe ρp ∧ fluxFraction w.me w.mp ρe ρp < 1

-- @@ Proof
lemma alpha_neg {α β : ℝ} (hβ : 0 < β) (h : GLCondensed α β) : α < 0 := by
  by_contra hα
  push_neg at hα
  apply h
  intro σ hσ
  unfold glFree
  have h1 : 0 ≤ α * σ := mul_nonneg hα hσ
  have h2 : 0 ≤ β / 2 * σ ^ 2 := mul_nonneg (by linarith) (sq_nonneg σ)
  have h3 : (0:ℝ) ^ 2 = 0 := by norm_num
  rw [h3, mul_zero, mul_zero, add_zero]
  linarith

lemma minimizer {α β : ℝ} (hβ : 0 < β) (σ : ℝ) :
    glFree α β (-α / β) ≤ glFree α β σ := by
  unfold glFree
  have hβ' : β ≠ 0 := hβ.ne'
  have key : α * σ + β / 2 * σ ^ 2 - (α * (-α / β) + β / 2 * (-α / β) ^ 2)
      = β / 2 * (σ + α / β) ^ 2 := by
    field_simp
    ring
  have : 0 ≤ β / 2 * (σ + α / β) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  linarith

lemma ground_pos {α β : ℝ} (hβ : 0 < β) (hα : α < 0) : IsGLGround α β (-α / β) :=
  ⟨le_of_lt (div_pos (neg_pos.mpr hα) hβ), fun σ _ => minimizer hβ σ⟩

lemma frac_bounds {me mp a b : ℝ} (hme : 0 < me) (hmp : 0 < mp) (ha : 0 < a) (hb : 0 < b) :
    0 < fluxFraction me mp a b ∧ fluxFraction me mp a b < 1 := by
  unfold fluxFraction
  have h1 : 0 < a / me := div_pos ha hme
  have h2 : 0 < b / mp := div_pos hb hmp
  constructor
  · exact div_pos h1 (add_pos h1 h2)
  · rw [div_lt_one (add_pos h1 h2)]
    linarith

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨P, T, hP, hT, hL, hM, he, hp⟩
  have hβe := w.βe_pos P T
  have hβp := w.βp_pos P T
  have hae := alpha_neg hβe he
  have hap := alpha_neg hβp hp
  have hme := w.me_pos
  have hmp : 0 < w.mp := lt_trans w.me_pos w.me_lt_mp
  refine ⟨P, T, hP, hT, hL, hM, -(w.αe P T) / (w.βe P T), -(w.αp P T) / (w.βp P T),
    ground_pos hβe hae, ground_pos hβp hap, ?_⟩
  exact frac_bounds hme hmp (div_pos (neg_pos.mpr hae) hβe) (div_pos (neg_pos.mpr hap) hβp)

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨{ αe := fun _ _ => -1, βe := fun _ _ => 1,
            αp := fun _ _ => -1, βp := fun _ _ => 1,
            βe_pos := fun _ _ => one_pos, βp_pos := fun _ _ => one_pos,
            me := 1, mp := 1836, me_pos := one_pos, me_lt_mp := by norm_num,
            isLiquid := fun _ _ => False, isMetal := fun _ _ => True }, ?_⟩
  rintro ⟨P, T, _, _, h, _⟩
  exact h

lemma frac_pos_left {me mp a b : ℝ} (ha : 0 ≤ a) (h : 0 < fluxFraction me mp a b) :
    0 < a := by
  rcases ha.lt_or_eq with h' | h'
  · exact h'
  · rw [← h'] at h
    unfold fluxFraction at h
    simp at h

lemma frac_lt_right {me mp a b : ℝ} (hme : 0 < me) (ha : 0 < a) (hb : 0 ≤ b)
    (h : fluxFraction me mp a b < 1) : 0 < b := by
  rcases hb.lt_or_eq with h' | h'
  · exact h'
  · have hx : 0 < a / me := div_pos ha hme
    rw [← h'] at h
    unfold fluxFraction at h
    rw [zero_div, add_zero, div_self hx.ne'] at h
    exact absurd h (lt_irrefl 1)

lemma condensed_of_ground {α β ρ : ℝ} (hβ : 0 < β) (hρ : 0 < ρ)
    (hg : ∀ σ : ℝ, 0 ≤ σ → glFree α β ρ ≤ glFree α β σ) : GLCondensed α β := by
  intro h0
  have a1 := h0 ρ hρ.le
  have a2 := hg (ρ / 2) (by linarith)
  unfold glFree at a1 a2
  have hY : 0 < β * ρ ^ 2 := mul_pos hβ (pow_pos hρ 2)
  nlinarith [hY]

theorem reverse : ∀ w : World, Result w → Hypothesis w := by
  rintro w ⟨P, T, hP, hT, hL, hM, ρe, ρp, ⟨he0, heg⟩, ⟨hp0, hpg⟩, hf0, hf1⟩
  have hρe : 0 < ρe := frac_pos_left he0 hf0
  have hρp : 0 < ρp := frac_lt_right w.me_pos hρe hp0 hf1
  exact ⟨P, T, hP, hT, hL, hM, condensed_of_ground (w.βe_pos P T) hρe heg,
    condensed_of_ground (w.βp_pos P T) hρp hpg⟩
