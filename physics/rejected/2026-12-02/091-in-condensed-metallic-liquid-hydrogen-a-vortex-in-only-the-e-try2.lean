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
/-- Equilibrium GL density of one condensate: the minimiser of `glFree` on `ρ ≥ 0`. -/
def eqDensity (α β : ℝ) : ℝ := max 0 (-α / β)

/-- London phase stiffness `ρ/m` of the electron condensate at `(P, T)`. -/
def stiffE (w : World) (P T : ℝ) : ℝ := eqDensity (w.αe P T) (w.βe P T) / w.me

/-- London phase stiffness `ρ/m` of the proton condensate at `(P, T)`. -/
def stiffP (w : World) (P T : ℝ) : ℝ := eqDensity (w.αp P T) (w.βp P T) / w.mp

/-- London energy of a vortex with electron winding `ne`, proton winding `np` and
    enclosed flux `a` (in flux quanta). Electrons have charge −e and protons +e,
    so they couple to the shared vector potential with opposite signs. -/
def vortexE (ke kp ne np a : ℝ) : ℝ := ke * (ne + a) ^ 2 + kp * (np - a) ^ 2

/-- At some megabar, positive-temperature, metallic liquid state, the elementary
    electron vortex and the elementary proton vortex each have a unique
    energy-minimising flux, and that flux is a strict fraction of one flux quantum. -/
def Result (w : World) : Prop :=
  ∃ P T : ℝ, 1e11 ≤ P ∧ 0 < T ∧ w.isLiquid P T ∧ w.isMetal P T ∧
    (∃ a : ℝ, -1 < a ∧ a < 0 ∧ ∀ y : ℝ, y ≠ a →
      vortexE (stiffE w P T) (stiffP w P T) 1 0 a < vortexE (stiffE w P T) (stiffP w P T) 1 0 y) ∧
    (∃ b : ℝ, 0 < b ∧ b < 1 ∧ ∀ y : ℝ, y ≠ b →
      vortexE (stiffE w P T) (stiffP w P T) 0 1 b < vortexE (stiffE w P T) (stiffP w P T) 0 1 y)

-- @@ Proof
lemma alpha_neg {α β : ℝ} (hβ : 0 < β) (h : GLCondensed α β) : α < 0 := by
  by_contra hα
  push_neg at hα
  exact h (fun σ hσ => by
    simp only [glFree]
    nlinarith [mul_nonneg hα hσ, mul_nonneg hβ.le (sq_nonneg σ)])

lemma eqDensity_pos {α β : ℝ} (hβ : 0 < β) (hα : α < 0) : 0 < eqDensity α β := by
  unfold eqDensity
  exact lt_max_of_lt_right (div_pos (neg_pos.mpr hα) hβ)

lemma eqDensity_nonneg (α β : ℝ) : 0 ≤ eqDensity α β := by
  unfold eqDensity
  exact le_max_left _ _

lemma eqDensity_zero {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) : eqDensity α β = 0 := by
  unfold eqDensity
  apply max_eq_left
  rw [neg_div]
  linarith [div_nonneg hα hβ.le]

lemma elec_vortex {ke kp : ℝ} (hke : 0 < ke) (hkp : 0 < kp) :
    ∃ a : ℝ, -1 < a ∧ a < 0 ∧ ∀ y : ℝ, y ≠ a → vortexE ke kp 1 0 a < vortexE ke kp 1 0 y := by
  have hs : 0 < ke + kp := add_pos hke hkp
  have hs' : ke + kp ≠ 0 := hs.ne'
  obtain ⟨a, ha_def⟩ : ∃ a : ℝ, a = -(ke / (ke + kp)) := ⟨_, rfl⟩
  have ha : (ke + kp) * a = -ke := by
    rw [ha_def]
    field_simp
  refine ⟨a, ?_, ?_, ?_⟩
  · have : ke / (ke + kp) < 1 := (div_lt_one hs).mpr (by linarith)
    rw [ha_def]; linarith
  · have : 0 < ke / (ke + kp) := div_pos hke hs
    rw [ha_def]; linarith
  · intro y hy
    have key : vortexE ke kp 1 0 y - vortexE ke kp 1 0 a = (ke + kp) * (y - a) ^ 2 := by
      unfold vortexE
      linear_combination (2 * y - 2 * a) * ha
    have hsq : 0 < (y - a) ^ 2 :=
      lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.mpr hy)))
    nlinarith [mul_pos hs hsq]

lemma prot_vortex {ke kp : ℝ} (hke : 0 < ke) (hkp : 0 < kp) :
    ∃ b : ℝ, 0 < b ∧ b < 1 ∧ ∀ y : ℝ, y ≠ b → vortexE ke kp 0 1 b < vortexE ke kp 0 1 y := by
  have hs : 0 < ke + kp := add_pos hke hkp
  have hs' : ke + kp ≠ 0 := hs.ne'
  obtain ⟨b, hb_def⟩ : ∃ b : ℝ, b = kp / (ke + kp) := ⟨_, rfl⟩
  have hb : (ke + kp) * b = kp := by
    rw [hb_def]
    field_simp
  refine ⟨b, ?_, ?_, ?_⟩
  · rw [hb_def]; exact div_pos hkp hs
  · rw [hb_def]; exact (div_lt_one hs).mpr (by linarith)
  · intro y hy
    have key : vortexE ke kp 0 1 y - vortexE ke kp 0 1 b = (ke + kp) * (y - b) ^ 2 := by
      unfold vortexE
      linear_combination (2 * y - 2 * b) * hb
    have hsq : 0 < (y - b) ^ 2 :=
      lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.mpr hy)))
    nlinarith [mul_pos hs hsq]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨P, T, hP, hT, hL, hM, he, hp⟩
  have hke : 0 < stiffE w P T :=
    div_pos (eqDensity_pos (w.βe_pos P T) (alpha_neg (w.βe_pos P T) he)) w.me_pos
  have hkp : 0 < stiffP w P T :=
    div_pos (eqDensity_pos (w.βp_pos P T) (alpha_neg (w.βp_pos P T) hp))
      (lt_trans w.me_pos w.me_lt_mp)
  exact ⟨P, T, hP, hT, hL, hM, elec_vortex hke hkp, prot_vortex hke hkp⟩

/-- A world in which only the electrons condense. -/
def wNo : World :=
  { αe := fun _ _ => -1, βe := fun _ _ => 1,
    αp := fun _ _ => 1, βp := fun _ _ => 1,
    βe_pos := fun _ _ => one_pos, βp_pos := fun _ _ => one_pos,
    me := 1, mp := 1836, me_pos := one_pos, me_lt_mp := by norm_num,
    isLiquid := fun _ _ => True, isMetal := fun _ _ => True }

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨wNo, ?_⟩
  rintro ⟨P, T, _, _, _, _, _, ⟨b, hb0, _, hb⟩⟩
  have h := hb 0 hb0.ne
  have hkp : stiffP wNo P T = 0 := by
    unfold stiffP
    rw [eqDensity_zero (by simp [wNo]) (wNo.βp_pos P T), zero_div]
  have hke : 0 ≤ stiffE wNo P T := div_nonneg (eqDensity_nonneg _ _) wNo.me_pos.le
  rw [hkp] at h
  unfold vortexE at h
  nlinarith [mul_nonneg hke (sq_nonneg b)]
