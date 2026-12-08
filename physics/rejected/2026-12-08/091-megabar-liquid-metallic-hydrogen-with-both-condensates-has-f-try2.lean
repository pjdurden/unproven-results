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
/-- Equilibrium superfluid density `ρ = -α/β` of a GL condensate. -/
def condDensity (α β : ℝ) : ℝ := -α / β

/-- Phase stiffness `ρ / m` of a condensate of particles of mass `m`. -/
def phaseStiff (α β m : ℝ) : ℝ := condDensity α β / m

/-- Gauge-coupled gradient energy density (units e = ħ = 1) for phase gradients
    `ge`, `gp` and vector potential `A`; electron charge −1, proton charge +1. -/
def gradE (a b ge gp A : ℝ) : ℝ := a * (ge + A) ^ 2 + b * (gp - A) ^ 2

/-- The screening vector potential selected by the charged mode. -/
def screen (a b ge gp : ℝ) : ℝ := (b * gp - a * ge) / (a + b)

/-- Stiffness of the neutral (θe + θp) superfluid mode. -/
def neutralStiff (a b : ℝ) : ℝ := a * b / (a + b)

/-- Vortex and screening physics of a two-component charged condensate with
    stiffnesses `a` (electrons) and `b` (protons). -/
def VortexPhysics (a b : ℝ) : Prop :=
  0 < a ∧ 0 < b ∧
  (∀ ge gp A : ℝ, gradE a b ge gp (screen a b ge gp) ≤ gradE a b ge gp A) ∧
  (∀ ge gp : ℝ, gradE a b ge gp (screen a b ge gp) = neutralStiff a b * (ge + gp) ^ 2) ∧
  0 < neutralStiff a b ∧ neutralStiff a b < a ∧ neutralStiff a b < b ∧
  0 < -screen a b 1 0 ∧ -screen a b 1 0 < 1 ∧
  0 < screen a b 0 1 ∧ screen a b 0 1 < 1 ∧
  screen a b 0 1 - screen a b 1 0 = 1

def Result (w : World) : Prop :=
  ∃ P T : ℝ, 1e11 ≤ P ∧ 0 < T ∧ w.isLiquid P T ∧ w.isMetal P T ∧
    VortexPhysics (phaseStiff (w.αe P T) (w.βe P T) w.me)
                  (phaseStiff (w.αp P T) (w.βp P T) w.mp)

-- @@ Proof
lemma alpha_neg {α β : ℝ} (hβ : 0 < β) (h : GLCondensed α β) : α < 0 := by
  by_contra hα
  push_neg at hα
  apply h
  intro σ hσ
  unfold glFree
  nlinarith [mul_nonneg hα hσ, mul_nonneg hβ.le (sq_nonneg σ)]

lemma condensed_of_neg {α β : ℝ} (hβ : 0 < β) (hα : α < 0) : GLCondensed α β := by
  intro h
  have h1 := h (-α / β) (div_nonneg (by linarith) hβ.le)
  have hβ' : β ≠ 0 := hβ.ne'
  have key : glFree α β (-α / β) = -(α ^ 2 / (2 * β)) := by
    unfold glFree
    field_simp <;> ring
  have h0 : glFree α β 0 = 0 := by unfold glFree; ring
  have hsq : 0 < α ^ 2 := by nlinarith
  have hp : 0 < α ^ 2 / (2 * β) := div_pos hsq (by linarith)
  linarith

lemma stiff_pos {α β m : ℝ} (hβ : 0 < β) (hm : 0 < m) (hα : α < 0) :
    0 < phaseStiff α β m := by
  unfold phaseStiff condDensity
  exact div_pos (div_pos (neg_pos.mpr hα) hβ) hm

lemma alpha_neg_of_stiff {α β m : ℝ} (hβ : 0 < β) (hm : 0 < m)
    (h : 0 < phaseStiff α β m) : α < 0 := by
  by_contra hα
  push_neg at hα
  have e : phaseStiff α β m = -(α / β / m) := by
    unfold phaseStiff condDensity; ring
  have hn : 0 ≤ α / β / m := div_nonneg (div_nonneg hα hβ.le) hm.le
  linarith

lemma vortex (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : VortexPhysics a b := by
  have hab : 0 < a + b := add_pos ha hb
  have hne : a + b ≠ 0 := hab.ne'
  have key : ∀ ge gp A : ℝ, gradE a b ge gp A =
      neutralStiff a b * (ge + gp) ^ 2 + (a + b) * (A - screen a b ge gp) ^ 2 := by
    intro ge gp A
    unfold gradE neutralStiff screen
    field_simp <;> ring
  have res : ∀ ge gp : ℝ, gradE a b ge gp (screen a b ge gp)
      = neutralStiff a b * (ge + gp) ^ 2 := by
    intro ge gp
    rw [key]
    ring
  have hK : 0 < neutralStiff a b := by
    unfold neutralStiff
    exact div_pos (mul_pos ha hb) hab
  have hse : -screen a b 1 0 = a / (a + b) := by unfold screen; ring
  have hsp : screen a b 0 1 = b / (a + b) := by unfold screen; ring
  refine ⟨ha, hb, ?_, res, hK, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ge gp A
    rw [res, key ge gp A]
    have := mul_nonneg hab.le (sq_nonneg (A - screen a b ge gp))
    linarith
  · unfold neutralStiff
    rw [mul_div_assoc]
    exact mul_lt_of_lt_one_right ha ((div_lt_one hab).mpr (by linarith))
  · unfold neutralStiff
    rw [mul_comm a b, mul_div_assoc]
    exact mul_lt_of_lt_one_right hb ((div_lt_one hab).mpr (by linarith))
  · rw [hse]; exact div_pos ha hab
  · rw [hse]; exact (div_lt_one hab).mpr (by linarith)
  · rw [hsp]; exact div_pos hb hab
  · rw [hsp]; exact (div_lt_one hab).mpr (by linarith)
  · unfold screen
    rw [div_sub_div_same, div_eq_one_iff_eq hne]
    ring

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨P, T, hP, hT, hL, hM, he, hp⟩
  refine ⟨P, T, hP, hT, hL, hM, vortex _ _ ?_ ?_⟩
  · exact stiff_pos (w.βe_pos P T) w.me_pos (alpha_neg (w.βe_pos P T) he)
  · exact stiff_pos (w.βp_pos P T) (w.me_pos.trans w.me_lt_mp)
      (alpha_neg (w.βp_pos P T) hp)

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨{ αe := fun _ _ => -1, βe := fun _ _ => 1,
            αp := fun _ _ => -1, βp := fun _ _ => 1,
            βe_pos := fun _ _ => one_pos, βp_pos := fun _ _ => one_pos,
            me := 1, mp := 1836, me_pos := one_pos, me_lt_mp := by norm_num,
            isLiquid := fun _ _ => False, isMetal := fun _ _ => True }, ?_⟩
  rintro ⟨P, T, _, _, h, _⟩
  exact h

theorem reverse : ∀ w : World, Result w → Hypothesis w := by
  rintro w ⟨P, T, hP, hT, hL, hM, hV⟩
  unfold VortexPhysics at hV
  obtain ⟨ha, hb, -⟩ := hV
  exact ⟨P, T, hP, hT, hL, hM,
    condensed_of_neg (w.βe_pos P T) (alpha_neg_of_stiff (w.βe_pos P T) w.me_pos ha),
    condensed_of_neg (w.βp_pos P T)
      (alpha_neg_of_stiff (w.βp_pos P T) (w.me_pos.trans w.me_lt_mp) hb)⟩
