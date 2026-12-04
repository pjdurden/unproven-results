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
/-- London phase-gradient energy density of the two condensates (ħ = e = 1):
    electrons (charge −1) with phase gradient `ue`, protons (charge +1) with
    phase gradient `up`, both coupled to the shared vector potential `a`. -/
def londonEnergy (w : World) (ρe ρp ue up a : ℝ) : ℝ :=
  ρe / w.me * (ue + a) ^ 2 + ρp / w.mp * (up - a) ^ 2

/-- `ρ` is an equilibrium (global GL minimiser on `ρ ≥ 0`) density. -/
def IsGLMin (α β ρ : ℝ) : Prop :=
  0 ≤ ρ ∧ ∀ σ : ℝ, 0 ≤ σ → glFree α β ρ ≤ glFree α β σ

/-- With a unit winding of the electron phase only (`ue = 1`, `up = 0`), the
    London energy has a unique minimising vector potential `a`, and the trapped
    flux `-a` (in flux quanta) is strictly fractional: `-1 < a < 0`. -/
def Result (w : World) : Prop :=
  ∃ P T : ℝ, 1e11 ≤ P ∧ 0 < T ∧ w.isLiquid P T ∧ w.isMetal P T ∧
    ∃ ρe ρp : ℝ, IsGLMin (w.αe P T) (w.βe P T) ρe ∧ IsGLMin (w.αp P T) (w.βp P T) ρp ∧
      ∃ a : ℝ, -1 < a ∧ a < 0 ∧
        ∀ b : ℝ, b ≠ a → londonEnergy w ρe ρp 1 0 a < londonEnergy w ρe ρp 1 0 b

-- @@ Proof
lemma condensed_neg {α β : ℝ} (hβ : 0 < β) (hc : GLCondensed α β) : α < 0 := by
  by_contra hα
  push_neg at hα
  apply hc
  intro σ hσ
  unfold glFree
  nlinarith [mul_nonneg hα hσ, mul_nonneg hβ.le (sq_nonneg σ)]

lemma glMin_of {α β : ℝ} (hβ : 0 < β) (ρ : ℝ) (hρ : β * ρ = -α) (σ : ℝ) :
    glFree α β ρ ≤ glFree α β σ := by
  unfold glFree
  have hα : α = -(β * ρ) := by linarith
  subst hα
  nlinarith [mul_nonneg hβ.le (sq_nonneg (σ - ρ))]

lemma key_div {α β : ℝ} (hβ : 0 < β) : β * (-α / β) = -α := by
  have := hβ.ne'
  field_simp

lemma isGLMin_of_neg {α β : ℝ} (hβ : 0 < β) (hα : α < 0) : IsGLMin α β (-α / β) := by
  refine ⟨div_nonneg (by linarith) hβ.le, ?_⟩
  intro σ _
  exact glMin_of hβ (-α / β) (key_div hβ) σ

lemma neg_free {α β : ℝ} (hβ : 0 < β) (s : ℝ) (hs : 0 < s) (key : β * s = -α) :
    glFree α β s < glFree α β 0 := by
  unfold glFree
  have e : α * s = -(β * s) * s := by rw [key]; ring
  nlinarith [mul_pos hβ (mul_pos hs hs)]

lemma condensed_of_neg {α β : ℝ} (hβ : 0 < β) (hα : α < 0) : GLCondensed α β := by
  intro h
  have hpos : 0 < -α / β := div_pos (by linarith) hβ
  have h1 := h (-α / β) hpos.le
  exact absurd h1 (not_le.mpr (neg_free hβ _ hpos (key_div hβ)))

lemma pos_of_min {α β ρ : ℝ} (hm : IsGLMin α β ρ) (hβ : 0 < β) (hρ : 0 < ρ) : α < 0 := by
  by_contra hα
  push_neg at hα
  have h0 := hm.2 0 le_rfl
  unfold glFree at h0
  nlinarith [mul_nonneg hα hρ.le, mul_pos hβ (mul_pos hρ hρ)]

lemma frac_min (ce cp : ℝ) (hce : 0 < ce) (hcp : 0 < cp) :
    -1 < -ce / (ce + cp) ∧ -ce / (ce + cp) < 0 ∧
      ∀ b : ℝ, b ≠ -ce / (ce + cp) →
        ce * (1 + -ce / (ce + cp)) ^ 2 + cp * (0 - -ce / (ce + cp)) ^ 2 <
          ce * (1 + b) ^ 2 + cp * (0 - b) ^ 2 := by
  have hs : 0 < ce + cp := by linarith
  have h1 : (ce + cp) * (-ce / (ce + cp)) = -ce := key_div hs
  generalize hA : -ce / (ce + cp) = a at h1 ⊢
  refine ⟨?_, ?_, ?_⟩
  · by_contra h
    push_neg at h
    nlinarith [mul_le_mul_of_nonneg_left h hs.le]
  · by_contra h
    push_neg at h
    nlinarith [mul_nonneg hs.le h]
  · intro b hb
    have hne : b - a ≠ 0 := sub_ne_zero.mpr hb
    have hd : 0 < (b - a) ^ 2 :=
      lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hne))
    have key : ce * (1 + b) ^ 2 + cp * (0 - b) ^ 2 - (ce * (1 + a) ^ 2 + cp * (0 - a) ^ 2)
        = (ce + cp) * (b - a) ^ 2 := by
      linear_combination (2 * (b - a)) * h1
    nlinarith [mul_pos hs hd]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w ⟨P, T, hP, hT, hL, hM, he, hp⟩
  have hαe := condensed_neg (w.βe_pos P T) he
  have hαp := condensed_neg (w.βp_pos P T) hp
  have hρe : 0 < -(w.αe P T) / (w.βe P T) := div_pos (by linarith) (w.βe_pos P T)
  have hρp : 0 < -(w.αp P T) / (w.βp P T) := div_pos (by linarith) (w.βp_pos P T)
  have hmp : 0 < w.mp := lt_trans w.me_pos w.me_lt_mp
  have hce : 0 < -(w.αe P T) / (w.βe P T) / w.me := div_pos hρe w.me_pos
  have hcp : 0 < -(w.αp P T) / (w.βp P T) / w.mp := div_pos hρp hmp
  obtain ⟨h1, h2, h3⟩ := frac_min _ _ hce hcp
  refine ⟨P, T, hP, hT, hL, hM, -(w.αe P T) / (w.βe P T), -(w.αp P T) / (w.βp P T),
    isGLMin_of_neg (w.βe_pos P T) hαe, isGLMin_of_neg (w.βp_pos P T) hαp, _, h1, h2, ?_⟩
  intro b hb
  unfold londonEnergy
  exact h3 b hb

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨{ αe := fun _ _ => 1, βe := fun _ _ => 1,
            αp := fun _ _ => -1, βp := fun _ _ => 1,
            βe_pos := fun _ _ => one_pos, βp_pos := fun _ _ => one_pos,
            me := 1, mp := 1836, me_pos := one_pos, me_lt_mp := by norm_num,
            isLiquid := fun _ _ => True, isMetal := fun _ _ => True }, ?_⟩
  rintro ⟨P, T, _, _, _, _, ρe, ρp, he, hp, a, _, ha2, hmin⟩
  have h0 : glFree 1 1 ρe ≤ glFree 1 1 0 := he.2 0 le_rfl
  have hge : 0 ≤ ρe := he.1
  unfold glFree at h0
  have hρe : ρe = 0 := le_antisymm (by nlinarith) hge
  have hp0 : 0 ≤ ρp := hp.1
  have key : (0:ℝ) / 1 * (1 + a) ^ 2 + ρp / 1836 * (0 - a) ^ 2 <
      0 / 1 * (1 + 0) ^ 2 + ρp / 1836 * (0 - 0) ^ 2 := by
    have := hmin 0 ha2.ne'
    rw [hρe] at this
    exact this
  nlinarith [mul_nonneg (div_nonneg hp0 (by norm_num : (0:ℝ) ≤ 1836)) (sq_nonneg (0 - a))]

theorem reverse : ∀ w : World, Result w → Hypothesis w := by
  intro w ⟨P, T, hP, hT, hL, hM, ρe, ρp, he, hp, a, ha1, ha2, hmin⟩
  have hmp : 0 < w.mp := lt_trans w.me_pos w.me_lt_mp
  have hρe : 0 < ρe := by
    rcases lt_or_eq_of_le he.1 with h | h
    · exact h
    · exfalso
      have hlt := hmin 0 ha2.ne'
      rw [← h] at hlt
      have hcp : 0 ≤ ρp / w.mp := div_nonneg hp.1 hmp.le
      have hA : 0 ≤ londonEnergy w 0 ρp 1 0 a := by
        unfold londonEnergy
        rw [zero_div, zero_mul, zero_add]
        exact mul_nonneg hcp (sq_nonneg _)
      have hB : londonEnergy w 0 ρp 1 0 0 = 0 := by
        unfold londonEnergy
        norm_num
      linarith
  have hρp : 0 < ρp := by
    rcases lt_or_eq_of_le hp.1 with h | h
    · exact h
    · exfalso
      have hlt := hmin (-1) ha1.ne
      rw [← h] at hlt
      have hce : 0 ≤ ρe / w.me := div_nonneg he.1 w.me_pos.le
      have hA : 0 ≤ londonEnergy w ρe 0 1 0 a := by
        unfold londonEnergy
        rw [zero_div, zero_mul, add_zero]
        exact mul_nonneg hce (sq_nonneg _)
      have hB : londonEnergy w ρe 0 1 0 (-1) = 0 := by
        unfold londonEnergy
        norm_num
      linarith
  exact ⟨P, T, hP, hT, hL, hM,
    condensed_of_neg (w.βe_pos P T) (pos_of_min he (w.βe_pos P T) hρe),
    condensed_of_neg (w.βp_pos P T) (pos_of_min hp (w.βp_pos P T) hρp)⟩
