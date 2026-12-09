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
/-- Total homogeneous GL free energy of the electron and proton condensates at (P, T). -/
def twoFree (w : World) (P T ρe ρp : ℝ) : ℝ :=
  glFree (w.αe P T) (w.βe P T) ρe + glFree (w.αp P T) (w.βp P T) ρp

/-- Kinetic (London) energy of uniform phase gradients `ge`, `gp` of the electron
    (charge −e) and proton (charge +e) condensates with London weights `ae`, `ap`,
    in a uniform vector potential `a` (units with e = 1). -/
def twist (ae ap ge gp a : ℝ) : ℝ :=
  ae / 2 * (ge - a) ^ 2 + ap / 2 * (gp + a) ^ 2

/-- Stiffness of the gauge-neutral phase mode: harmonic combination of the weights. -/
def neutralStiffness (ae ap : ℝ) : ℝ := ae * ap / (ae + ap)

def Result (w : World) : Prop :=
  ∃ P T : ℝ, 1e11 ≤ P ∧ 0 < T ∧
    ∃ ρe ρp : ℝ, 0 ≤ ρe ∧ 0 ≤ ρp ∧
      (∀ σe σp : ℝ, 0 ≤ σe → 0 ≤ σp → twoFree w P T ρe ρp ≤ twoFree w P T σe σp) ∧
      0 < neutralStiffness (ρe / w.me) (ρp / w.mp) ∧
      ∀ ge gp : ℝ,
        (∀ a : ℝ, neutralStiffness (ρe / w.me) (ρp / w.mp) / 2 * (ge + gp) ^ 2
            ≤ twist (ρe / w.me) (ρp / w.mp) ge gp a) ∧
        ∃ a : ℝ, twist (ρe / w.me) (ρp / w.mp) ge gp a
            = neutralStiffness (ρe / w.me) (ρp / w.mp) / 2 * (ge + gp) ^ 2

-- @@ Proof
lemma alpha_neg {α β : ℝ} (hβ : 0 < β) (h : GLCondensed α β) : α < 0 := by
  by_contra hα
  have hα' : 0 ≤ α := not_lt.mp hα
  apply h
  intro σ hσ
  simp only [glFree]
  nlinarith [mul_nonneg hα' hσ, mul_nonneg hβ.le (sq_nonneg σ)]

lemma gl_min (α β σ : ℝ) (hβ : 0 < β) : glFree α β (-(α / β)) ≤ glFree α β σ := by
  obtain ⟨k, rfl⟩ : ∃ k, α = k * β := ⟨α / β, (div_mul_cancel₀ α hβ.ne').symm⟩
  rw [mul_div_cancel_right₀ k hβ.ne']
  unfold glFree
  nlinarith [mul_nonneg hβ.le (sq_nonneg (σ + k))]

lemma stiff_pos {ae ap : ℝ} (hae : 0 < ae) (hap : 0 < ap) :
    0 < neutralStiffness ae ap :=
  div_pos (mul_pos hae hap) (add_pos hae hap)

lemma stiff_mul {ae ap : ℝ} (hae : 0 < ae) (hap : 0 < ap) :
    neutralStiffness ae ap * (ae + ap) = ae * ap := by
  unfold neutralStiffness
  exact div_mul_cancel₀ _ (add_pos hae hap).ne'

lemma twist_lower {ae ap : ℝ} (hae : 0 < ae) (hap : 0 < ap) (ge gp a : ℝ) :
    neutralStiffness ae ap / 2 * (ge + gp) ^ 2 ≤ twist ae ap ge gp a := by
  have hD : 0 < ae + ap := add_pos hae hap
  have hK := stiff_mul hae hap
  have key : (ae + ap) * (twist ae ap ge gp a - neutralStiffness ae ap / 2 * (ge + gp) ^ 2)
      = (ae * (ge - a) - ap * (gp + a)) ^ 2 / 2 := by
    unfold twist
    linear_combination (-(ge + gp) ^ 2 / 2) * hK
  have h0 : 0 ≤ twist ae ap ge gp a - neutralStiffness ae ap / 2 * (ge + gp) ^ 2 := by
    by_contra hneg
    have hlt := mul_neg_of_pos_of_neg hD (not_le.mp hneg)
    rw [key] at hlt
    have : 0 ≤ (ae * (ge - a) - ap * (gp + a)) ^ 2 / 2 := by positivity
    linarith
  linarith

lemma twist_attained {ae ap : ℝ} (hae : 0 < ae) (hap : 0 < ap) (ge gp : ℝ) :
    ∃ a : ℝ, twist ae ap ge gp a = neutralStiffness ae ap / 2 * (ge + gp) ^ 2 := by
  have hD : ae + ap ≠ 0 := (add_pos hae hap).ne'
  have hK := stiff_mul hae hap
  obtain ⟨u, hu⟩ : ∃ u, ge + gp = u * (ae + ap) :=
    ⟨(ge + gp) / (ae + ap), (div_mul_cancel₀ _ hD).symm⟩
  have hgp : gp = u * (ae + ap) - ge := by linarith
  subst hgp
  refine ⟨ge - ap * u, ?_⟩
  unfold twist
  linear_combination (-(ae + ap) * u ^ 2 / 2) * hK

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨P, T, hP, hT, -, -, hce, hcp⟩
  have hae := alpha_neg (w.βe_pos P T) hce
  have hap := alpha_neg (w.βp_pos P T) hcp
  have hρe : 0 < -(w.αe P T / w.βe P T) :=
    neg_pos.mpr (div_neg_of_neg_of_pos hae (w.βe_pos P T))
  have hρp : 0 < -(w.αp P T / w.βp P T) :=
    neg_pos.mpr (div_neg_of_neg_of_pos hap (w.βp_pos P T))
  have hmp : 0 < w.mp := lt_trans w.me_pos w.me_lt_mp
  have he : 0 < -(w.αe P T / w.βe P T) / w.me := div_pos hρe w.me_pos
  have hp : 0 < -(w.αp P T / w.βp P T) / w.mp := div_pos hρp hmp
  refine ⟨P, T, hP, hT, _, _, hρe.le, hρp.le, ?_, stiff_pos he hp,
    fun ge gp => ⟨fun a => twist_lower he hp ge gp a, twist_attained he hp ge gp⟩⟩
  intro σe σp _ _
  unfold twoFree
  have h1 := gl_min (w.αe P T) (w.βe P T) σe (w.βe_pos P T)
  have h2 := gl_min (w.αp P T) (w.βp P T) σp (w.βp_pos P T)
  linarith

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨{ αe := fun _ _ => 1, βe := fun _ _ => 1,
            αp := fun _ _ => 1, βp := fun _ _ => 1,
            βe_pos := fun _ _ => one_pos, βp_pos := fun _ _ => one_pos,
            me := 1, mp := 1836, me_pos := one_pos, me_lt_mp := by norm_num,
            isLiquid := fun _ _ => True, isMetal := fun _ _ => True }, ?_⟩
  rintro ⟨P, T, -, -, ρe, ρp, h0e, h0p, hmin, hK, -⟩
  have h := hmin 0 0 le_rfl le_rfl
  simp only [twoFree, glFree] at h
  have hρe : ρe = 0 := by nlinarith [sq_nonneg ρe, sq_nonneg ρp]
  subst hρe
  simp [neutralStiffness] at hK
