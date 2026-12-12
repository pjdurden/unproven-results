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
/-- Homogeneous GL equilibrium density: the minimiser of `glFree α β` on `ρ ≥ 0`. -/
def eqDensity (α β : ℝ) : ℝ := max 0 (-α / β)

/-- London phase stiffness of the electron condensate, `ρe / me`. -/
def stiffE (w : World) (P T : ℝ) : ℝ := eqDensity (w.αe P T) (w.βe P T) / w.me

/-- London phase stiffness of the proton condensate, `ρp / mp`. -/
def stiffP (w : World) (P T : ℝ) : ℝ := eqDensity (w.αp P T) (w.βp P T) / w.mp

/-- Far-field London energy (per unit of `2π ln R`) of a vortex with electron phase
    winding `ne`, proton phase winding `np`, enclosing magnetic flux `a` in units of
    the flux quantum `h/e`. Electrons carry charge `-e`, protons `+e`. -/
def vortexE (w : World) (P T ne np a : ℝ) : ℝ :=
  stiffE w P T / 2 * (ne + a) ^ 2 + stiffP w P T / 2 * (np - a) ^ 2

/-- In megabar metallic liquid hydrogen, a pure proton vortex has a unique equilibrium
    flux `fp` and a pure electron vortex a unique equilibrium flux `-fe`, with both
    strictly between zero and one flux quantum and `fp + fe = 1`. -/
def Result (w : World) : Prop :=
  ∃ P T : ℝ, 1e11 ≤ P ∧ 0 < T ∧ w.isLiquid P T ∧ w.isMetal P T ∧
    ∃ fp fe : ℝ, 0 < fp ∧ fp < 1 ∧ 0 < fe ∧ fe < 1 ∧ fp + fe = 1 ∧
      (∀ a : ℝ, a ≠ fp → vortexE w P T 0 1 fp < vortexE w P T 0 1 a) ∧
      (∀ a : ℝ, a ≠ -fe → vortexE w P T 1 0 (-fe) < vortexE w P T 1 0 a)

-- @@ Proof
lemma alpha_neg {α β : ℝ} (hβ : 0 < β) (h : GLCondensed α β) : α < 0 := by
  by_contra hα
  push_neg at hα
  apply h
  intro σ hσ
  unfold glFree
  have h1 : 0 ≤ α * σ := mul_nonneg hα hσ
  have h2 : 0 ≤ β / 2 * σ ^ 2 :=
    mul_nonneg (div_nonneg hβ.le (by norm_num)) (sq_nonneg σ)
  nlinarith

lemma eqDensity_pos {α β : ℝ} (hβ : 0 < β) (hα : α < 0) : 0 < eqDensity α β := by
  unfold eqDensity
  exact lt_max_iff.mpr (Or.inr (div_pos (neg_pos.mpr hα) hβ))

lemma proton_vortex (K1 K2 a f : ℝ) (hf : f * (K1 + K2) = K2) :
    K1 / 2 * (0 + a) ^ 2 + K2 / 2 * (1 - a) ^ 2
      = K1 / 2 * (0 + f) ^ 2 + K2 / 2 * (1 - f) ^ 2 + (K1 + K2) / 2 * (a - f) ^ 2 := by
  linear_combination (a - f) * hf

lemma electron_vortex (K1 K2 a g : ℝ) (hg : g * (K1 + K2) = K1) :
    K1 / 2 * (1 + a) ^ 2 + K2 / 2 * (0 - a) ^ 2
      = K1 / 2 * (1 + -g) ^ 2 + K2 / 2 * (0 - -g) ^ 2
        + (K1 + K2) / 2 * (a - -g) ^ 2 := by
  linear_combination (-(a + g)) * hg

lemma sq_pos_of_ne' {x y : ℝ} (h : x ≠ y) : 0 < (x - y) ^ 2 :=
  lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.mpr h)))

lemma core (K1 K2 : ℝ) (h1 : 0 < K1) (h2 : 0 < K2) :
    ∃ fp fe : ℝ, 0 < fp ∧ fp < 1 ∧ 0 < fe ∧ fe < 1 ∧ fp + fe = 1 ∧
      (∀ a : ℝ, a ≠ fp →
        K1 / 2 * (0 + fp) ^ 2 + K2 / 2 * (1 - fp) ^ 2
          < K1 / 2 * (0 + a) ^ 2 + K2 / 2 * (1 - a) ^ 2) ∧
      (∀ a : ℝ, a ≠ -fe →
        K1 / 2 * (1 + -fe) ^ 2 + K2 / 2 * (0 - -fe) ^ 2
          < K1 / 2 * (1 + a) ^ 2 + K2 / 2 * (0 - a) ^ 2) := by
  have hS : 0 < K1 + K2 := add_pos h1 h2
  have hSne : K1 + K2 ≠ 0 := ne_of_gt hS
  have hf : K2 / (K1 + K2) * (K1 + K2) = K2 := by
    rw [div_mul_eq_mul_div, mul_div_assoc, div_self hSne, mul_one]
  have hg : K1 / (K1 + K2) * (K1 + K2) = K1 := by
    rw [div_mul_eq_mul_div, mul_div_assoc, div_self hSne, mul_one]
  have hfpos : 0 < K2 / (K1 + K2) := div_pos h2 hS
  have hgpos : 0 < K1 / (K1 + K2) := div_pos h1 hS
  have hsum : K2 / (K1 + K2) + K1 / (K1 + K2) = 1 := by
    have h : (K2 / (K1 + K2) + K1 / (K1 + K2)) * (K1 + K2) = 1 * (K1 + K2) := by
      linear_combination hf + hg
    exact mul_right_cancel₀ hSne h
  refine ⟨K2 / (K1 + K2), K1 / (K1 + K2), hfpos, by linarith, hgpos, by linarith,
    hsum, ?_, ?_⟩
  · intro a ha
    have hid := proton_vortex K1 K2 a _ hf
    have h3 : 0 < (K1 + K2) / 2 * (a - K2 / (K1 + K2)) ^ 2 :=
      mul_pos (by linarith) (sq_pos_of_ne' ha)
    linarith
  · intro a ha
    have hid := electron_vortex K1 K2 a _ hg
    have h3 : 0 < (K1 + K2) / 2 * (a - -(K1 / (K1 + K2))) ^ 2 :=
      mul_pos (by linarith) (sq_pos_of_ne' ha)
    linarith

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨P, T, hP, hT, hL, hM, hce, hcp⟩
  have hme : 0 < w.me := w.me_pos
  have hmp : 0 < w.mp := lt_trans w.me_pos w.me_lt_mp
  have hKe : 0 < stiffE w P T :=
    div_pos (eqDensity_pos (w.βe_pos P T) (alpha_neg (w.βe_pos P T) hce)) hme
  have hKp : 0 < stiffP w P T :=
    div_pos (eqDensity_pos (w.βp_pos P T) (alpha_neg (w.βp_pos P T) hcp)) hmp
  obtain ⟨fp, fe, h1, h2, h3, h4, h5, h6, h7⟩ := core (stiffE w P T) (stiffP w P T) hKe hKp
  exact ⟨P, T, hP, hT, hL, hM, fp, fe, h1, h2, h3, h4, h5, h6, h7⟩

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨{ αe := fun _ _ => 1, βe := fun _ _ => 1,
            αp := fun _ _ => 1, βp := fun _ _ => 1,
            βe_pos := fun _ _ => one_pos, βp_pos := fun _ _ => one_pos,
            me := 1, mp := 1836, me_pos := one_pos, me_lt_mp := by norm_num,
            isLiquid := fun _ _ => True, isMetal := fun _ _ => True }, ?_⟩
  rintro ⟨P, T, _, _, _, _, fp, fe, _, _, _, _, _, hmin, _⟩
  have h0 : eqDensity 1 1 = 0 := by
    unfold eqDensity
    rw [max_eq_left] <;> norm_num
  have h := hmin (fp + 1) (by intro hh; linarith)
  simp only [vortexE, stiffE, stiffP, h0] at h
  norm_num at h
