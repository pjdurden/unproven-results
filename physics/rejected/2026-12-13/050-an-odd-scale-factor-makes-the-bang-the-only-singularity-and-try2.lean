-- @@ Hyp
/-
  Hypothesis 50 (Boyle, Finn, Turok 2018, arXiv:1803.08928): the universe is one half of a
  CPT-symmetric pair. The Bang sits at conformal time τ = 0, and the τ < 0 branch is the
  CPT image of the τ > 0 branch: an antimatter universe running backward in time.

  The World holds kinematic data and standard modelling assumptions only:
  * a finite list of particle species, with the particle ↔ antiparticle map `conj`.
    CPT-theorem facts about single particles are fields: conj preserves mass and flips
    helicity, baryon number and lepton number.
  * a scale factor `a` in conformal time that vanishes at the Bang and is positive after it.
    Before the Bang it is left unconstrained.
  * number densities for each species, and a total entropy that obeys the second law on
    our side (τ ≥ 0).
  * labels for neutrinos and dark-matter species, so that consequences can be stated.
  The World does NOT impose any relation between the τ < 0 and τ > 0 branches.
  That relation is the hypothesis.
-/

structure World : Type where
  /-- number of particle species -/
  n : ℕ
  /-- particle ↦ antiparticle (C conjugation on species labels) -/
  conj : Fin n → Fin n
  conj_invol : ∀ s, conj (conj s) = s
  /-- rest mass in GeV -/
  mass : Fin n → ℝ
  mass_nonneg : ∀ s, 0 ≤ mass s
  mass_conj : ∀ s, mass (conj s) = mass s
  /-- helicity / handedness (in units of ½): CPT maps left-handed to right-handed antiparticle -/
  helicity : Fin n → ℤ
  helicity_conj : ∀ s, helicity (conj s) = - helicity s
  /-- baryon and lepton numbers -/
  baryon : Fin n → ℚ
  baryon_conj : ∀ s, baryon (conj s) = - baryon s
  lepton : Fin n → ℚ
  lepton_conj : ∀ s, lepton (conj s) = - lepton s
  /-- species labels -/
  isNeutrino : Fin n → Bool
  neutrino_conj : ∀ s, isNeutrino (conj s) = isNeutrino s
  isDarkMatter : Fin n → Bool
  /-- FLRW scale factor as a function of conformal time τ; Bang at τ = 0 -/
  a : ℝ → ℝ
  a_bang : a 0 = 0
  a_pos : ∀ τ, 0 < τ → 0 < a τ
  /-- number density of each species at conformal time τ -/
  density : Fin n → ℝ → ℝ
  density_nonneg : ∀ s τ, 0 ≤ density s τ
  /-- total entropy at conformal time τ; second law on our side of the Bang -/
  entropy : ℝ → ℝ
  second_law : MonotoneOn entropy (Set.Ici 0)

/-- The universe and its pre-Bang partner form a CPT-symmetric pair. Reflecting about the
Bang (τ ↦ -τ) sends the cosmological state to its CPT image:
* the conformal-time scale factor is odd (the T/P part of the reflection through the Bang);
* every species before the Bang is present with exactly the abundance its antiparticle has
  at the mirrored time after the Bang (the C part: an antimatter universe);
* entropy is mirror-symmetric, so it grows away from the Bang in both directions, and on the
  other side time's arrow points backward. -/
def Hypothesis (w : World) : Prop :=
  (∀ τ : ℝ, w.a (-τ) = - w.a τ) ∧
  (∀ (s : Fin w.n) (τ : ℝ), w.density s (-τ) = w.density (w.conj s) τ) ∧
  (∀ τ : ℝ, w.entropy (-τ) = w.entropy τ)

/-- A CPT-symmetric toy universe: a(τ) = τ. -/
def wSym : World where
  n := 1
  conj := fun s => s
  conj_invol := fun _ => rfl
  mass := fun _ => 0
  mass_nonneg := fun _ => le_refl 0
  mass_conj := fun _ => rfl
  helicity := fun _ => 0
  helicity_conj := fun _ => by simp
  baryon := fun _ => 0
  baryon_conj := fun _ => by simp
  lepton := fun _ => 0
  lepton_conj := fun _ => by simp
  isNeutrino := fun _ => false
  neutrino_conj := fun _ => rfl
  isDarkMatter := fun _ => false
  a := fun τ => τ
  a_bang := rfl
  a_pos := fun _ h => h
  density := fun _ _ => 1
  density_nonneg := fun _ _ => zero_le_one
  entropy := fun _ => 0
  second_law := monotoneOn_const

/-- A universe that "bounces" (a(τ) = |τ|) and so is not a CPT mirror. -/
def wBounce : World where
  n := 1
  conj := fun s => s
  conj_invol := fun _ => rfl
  mass := fun _ => 0
  mass_nonneg := fun _ => le_refl 0
  mass_conj := fun _ => rfl
  helicity := fun _ => 0
  helicity_conj := fun _ => by simp
  baryon := fun _ => 0
  baryon_conj := fun _ => by simp
  lepton := fun _ => 0
  lepton_conj := fun _ => by simp
  isNeutrino := fun _ => false
  neutrino_conj := fun _ => rfl
  isDarkMatter := fun _ => false
  a := fun τ => |τ|
  a_bang := abs_zero
  a_pos := fun _ h => abs_pos.mpr (ne_of_gt h)
  density := fun _ _ => 1
  density_nonneg := fun _ _ => zero_le_one
  entropy := fun _ => 0
  second_law := monotoneOn_const

theorem sat : ∃ w, Hypothesis w :=
  ⟨wSym, fun τ => by simp [wSym], fun _ _ => rfl, fun _ => rfl⟩

theorem notAlways : ∃ w, ¬ Hypothesis w := by
  refine ⟨wBounce, ?_⟩
  intro h
  have h1 : |(-1 : ℝ)| = -|(1 : ℝ)| := h.1 1
  norm_num at h1

-- @@ Stmt
/-- cosmic (proper) time elapsed since the Bang, t(τ) = ∫₀^τ a(σ) dσ -/
def cosmicTime (w : World) (τ : ℝ) : ℝ :=
  intervalIntegral w.a 0 τ MeasureTheory.volume

def Result (w : World) : Prop :=
  (∀ τ : ℝ, w.a τ = 0 ↔ τ = 0) ∧
  (∀ τ : ℝ, τ < 0 → w.a τ < 0) ∧
  (∀ τ : ℝ, cosmicTime w (-τ) = cosmicTime w τ) ∧
  (∀ τ : ℝ, τ ≠ 0 → IntervalIntegrable w.a MeasureTheory.volume 0 τ → 0 < cosmicTime w τ)

-- @@ Proof
theorem a_neg_of_neg (w : World) (h : ∀ τ : ℝ, w.a (-τ) = - w.a τ) {τ : ℝ} (hτ : τ < 0) :
    w.a τ < 0 := by
  have h1 := w.a_pos (-τ) (by linarith)
  rw [h] at h1
  linarith

theorem cosmic_even (w : World) (h : ∀ τ : ℝ, w.a (-τ) = - w.a τ) (τ : ℝ) :
    cosmicTime w (-τ) = cosmicTime w τ := by
  unfold cosmicTime
  have h1 : intervalIntegral (fun x => w.a (-x)) 0 τ MeasureTheory.volume
      = intervalIntegral w.a (-τ) 0 MeasureTheory.volume := by
    rw [intervalIntegral.integral_comp_neg, neg_zero]
  have hf : (fun x => w.a (-x)) = fun x => - w.a x := funext h
  have h2 : intervalIntegral (fun x => w.a (-x)) 0 τ MeasureTheory.volume
      = - intervalIntegral w.a 0 τ MeasureTheory.volume := by
    rw [hf]
    exact intervalIntegral.integral_neg
  have h3 : intervalIntegral w.a 0 (-τ) MeasureTheory.volume
      = - intervalIntegral w.a (-τ) 0 MeasureTheory.volume :=
    intervalIntegral.integral_symm (-τ) 0
  rw [h3, ← h1, h2, neg_neg]

theorem cosmic_pos (w : World) (h : ∀ τ : ℝ, w.a (-τ) = - w.a τ) (τ : ℝ) (hτ : τ ≠ 0)
    (hint : IntervalIntegrable w.a MeasureTheory.volume 0 τ) : 0 < cosmicTime w τ := by
  unfold cosmicTime
  rcases lt_or_gt_of_ne hτ with hlt | hgt
  · have hpos : 0 < intervalIntegral (fun x => - w.a x) τ 0 MeasureTheory.volume :=
      intervalIntegral.intervalIntegral_pos_of_pos_on hint.symm.neg
        (fun x hx => by
          show 0 < - w.a x
          rw [← h]
          exact w.a_pos _ (by linarith [hx.2])) hlt
    have e1 : intervalIntegral w.a 0 τ MeasureTheory.volume
        = - intervalIntegral w.a τ 0 MeasureTheory.volume :=
      intervalIntegral.integral_symm τ 0
    have e2 : intervalIntegral (fun x => - w.a x) τ 0 MeasureTheory.volume
        = - intervalIntegral w.a τ 0 MeasureTheory.volume :=
      intervalIntegral.integral_neg
    linarith
  · exact intervalIntegral.intervalIntegral_pos_of_pos_on hint
      (fun x hx => w.a_pos x hx.1) hgt

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  have h := hw.1
  refine ⟨fun τ => ⟨fun h0 => ?_, fun h0 => by rw [h0]; exact w.a_bang⟩,
    fun τ hτ => a_neg_of_neg w h hτ, cosmic_even w h,
    fun τ hτ hint => cosmic_pos w h τ hτ hint⟩
  rcases lt_trichotomy τ 0 with hlt | heq | hgt
  · exact absurd h0 (a_neg_of_neg w h hlt).ne
  · exact heq
  · exact absurd h0 (w.a_pos τ hgt).ne'

/-- A universe that is empty of expansion before the Bang: a(τ) = max(τ, 0). -/
def wHalf : World where
  n := 1
  conj := fun s => s
  conj_invol := fun _ => rfl
  mass := fun _ => 0
  mass_nonneg := fun _ => le_refl 0
  mass_conj := fun _ => rfl
  helicity := fun _ => 0
  helicity_conj := fun _ => by simp
  baryon := fun _ => 0
  baryon_conj := fun _ => by simp
  lepton := fun _ => 0
  lepton_conj := fun _ => by simp
  isNeutrino := fun _ => false
  neutrino_conj := fun _ => rfl
  isDarkMatter := fun _ => false
  a := fun τ => max τ 0
  a_bang := max_self 0
  a_pos := fun _ h => lt_max_of_lt_left h
  density := fun _ _ => 1
  density_nonneg := fun _ _ => zero_le_one
  entropy := fun _ => 0
  second_law := monotoneOn_const

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨wHalf, ?_⟩
  intro hr
  have h0 : wHalf.a (-1) = 0 := by
    show max (-1 : ℝ) 0 = 0
    norm_num
  have h1 := (hr.1 (-1)).1 h0
  norm_num at h1
