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
/-- `ρ` is an equilibrium density: it minimises the GL free energy on `ρ ≥ 0`. -/
def GLEquilibrium (α β ρ : ℝ) : Prop :=
  0 ≤ ρ ∧ ∀ σ : ℝ, 0 ≤ σ → glFree α β ρ ≤ glFree α β σ

/-- Magnetic flux, in units of the flux quantum, carried by a vortex with phase windings
    `ne` (electron condensate) and `np` (proton condensate) in a two-component London
    superconductor with phase stiffnesses `ρe/me` and `ρp/mp`. Windings are counted so
    that the composite vortex `(1,1)` carries exactly one quantum. -/
def fluxNumber (me mp ρe ρp : ℝ) (ne np : ℤ) : ℝ :=
  ((ne : ℝ) * (ρe / me) + (np : ℝ) * (ρp / mp)) / (ρe / me + ρp / mp)

def Result (w : World) : Prop :=
  ∃ P T : ℝ, 1e11 ≤ P ∧ 0 < T ∧ w.isLiquid P T ∧ w.isMetal P T ∧
    ∃ ρe ρp : ℝ, GLEquilibrium (w.αe P T) (w.βe P T) ρe ∧
      GLEquilibrium (w.αp P T) (w.βp P T) ρp ∧
      ∀ n : ℤ, fluxNumber w.me w.mp ρe ρp 1 0 ≠ n ∧ fluxNumber w.me w.mp ρe ρp 0 1 ≠ n

-- @@ Proof
lemma condensed_imp_neg {α β : ℝ} (hβ : 0 < β) (h : GLCondensed α β) : α < 0 := by
  by_contra hα
  push_neg at hα
  apply h
  intro σ hσ
  unfold glFree
  nlinarith [mul_nonneg hα hσ, mul_nonneg hβ.le (sq_nonneg σ)]

lemma neg_imp_condensed {α β : ℝ} (hβ : 0 < β) (hα : α < 0) : GLCondensed α β := by
  intro h
  have hβ0 : β ≠ 0 := ne_of_gt hβ
  have hρ : β * (-α / β) = -α := by field_simp
  have hpos : 0 < -α / β := div_pos (by linarith) hβ
  have hv := h (-α / β) hpos.le
  have e : glFree α β (-α / β) = α * (-α / β) / 2 := by
    unfold glFree
    linear_combination (-α / β) / 2 * hρ
  have e0 : glFree α β 0 = 0 := by unfold glFree; ring
  rw [e, e0] at hv
  have := mul_neg_of_neg_of_pos hα hpos
  linarith

lemma equilibrium_of_neg {α β : ℝ} (hβ : 0 < β) (hα : α < 0) :
    GLEquilibrium α β (-α / β) := by
  have hβ0 : β ≠ 0 := ne_of_gt hβ
  have hρ : β * (-α / β) = -α := by field_simp
  refine ⟨(div_pos (by linarith) hβ).le, ?_⟩
  intro σ _
  have e : glFree α β σ - glFree α β (-α / β) = β / 2 * (σ - (-α / β)) ^ 2 := by
    unfold glFree
    linear_combination (σ - (-α / β)) * hρ
  have : 0 ≤ β / 2 * (σ - (-α / β)) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  linarith

lemma pos_equilibrium_neg {α β ρ : ℝ} (hβ : 0 < β) (h : GLEquilibrium α β ρ)
    (hρ : 0 < ρ) : α < 0 := by
  by_contra hα
  push_neg at hα
  have h0 := h.2 0 le_rfl
  unfold glFree at h0
  nlinarith [mul_nonneg hα hρ.le, mul_pos hβ (pow_pos hρ 2)]

lemma flux10 (me mp ρe ρp : ℝ) :
    fluxNumber me mp ρe ρp 1 0 = (ρe / me) / (ρe / me + ρp / mp) := by
  simp only [fluxNumber, Int.cast_one, Int.cast_zero]
  ring

lemma flux01 (me mp ρe ρp : ℝ) :
    fluxNumber me mp ρe ρp 0 1 = (ρp / mp) / (ρe / me + ρp / mp) := by
  simp only [fluxNumber, Int.cast_one, Int.cast_zero]
  ring

lemma frac_not_int {x : ℝ} (h0 : 0 < x) (h1 : x < 1) (n : ℤ) : x ≠ n := by
  intro h
  rw [h] at h0 h1
  have a : (0 : ℤ) < n := by exact_mod_cast h0
  have b : n < 1 := by exact_mod_cast h1
  omega

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨P, T, hP, hT, hL, hM, he, hp⟩
  have hβe := w.βe_pos P T
  have hβp := w.βp_pos P T
  have hαe := condensed_imp_neg hβe he
  have hαp := condensed_imp_neg hβp hp
  have hme := w.me_pos
  have hmp : 0 < w.mp := lt_trans w.me_pos w.me_lt_mp
  have ha : 0 < -w.αe P T / w.βe P T / w.me := div_pos (div_pos (by linarith) hβe) hme
  have hb : 0 < -w.αp P T / w.βp P T / w.mp := div_pos (div_pos (by linarith) hβp) hmp
  refine ⟨P, T, hP, hT, hL, hM, -w.αe P T / w.βe P T, -w.αp P T / w.βp P T,
    equilibrium_of_neg hβe hαe, equilibrium_of_neg hβp hαp, fun n => ⟨?_, ?_⟩⟩
  · rw [flux10]
    exact frac_not_int (div_pos ha (by linarith))
      ((div_lt_one (by linarith)).mpr (by linarith)) n
  · rw [flux01]
    exact frac_not_int (div_pos hb (by linarith))
      ((div_lt_one (by linarith)).mpr (by linarith)) n

theorem reverse : ∀ w : World, Result w → Hypothesis w := by
  rintro w ⟨P, T, hP, hT, hL, hM, ρe, ρp, he, hp, hn⟩
  have hρe : 0 < ρe := by
    rcases eq_or_lt_of_le he.1 with h0 | h0
    · exfalso
      apply (hn 0).1
      rw [flux10, ← h0]
      simp
    · exact h0
  have hρp : 0 < ρp := by
    rcases eq_or_lt_of_le hp.1 with h0 | h0
    · exfalso
      apply (hn 0).2
      rw [flux01, ← h0]
      simp
    · exact h0
  exact ⟨P, T, hP, hT, hL, hM,
    neg_imp_condensed (w.βe_pos P T) (pos_equilibrium_neg (w.βe_pos P T) he hρe),
    neg_imp_condensed (w.βp_pos P T) (pos_equilibrium_neg (w.βp_pos P T) hp hρp)⟩

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨{ αe := fun _ _ => 1, βe := fun _ _ => 1,
            αp := fun _ _ => -1, βp := fun _ _ => 1,
            βe_pos := fun _ _ => one_pos, βp_pos := fun _ _ => one_pos,
            me := 1, mp := 1836, me_pos := one_pos, me_lt_mp := by norm_num,
            isLiquid := fun _ _ => True, isMetal := fun _ _ => True }, ?_⟩
  intro hR
  obtain ⟨P, T, _, _, _, _, he, _⟩ := reverse _ hR
  have h1 := condensed_imp_neg (by exact one_pos) he
  have h2 : (1 : ℝ) < 0 := h1
  linarith
