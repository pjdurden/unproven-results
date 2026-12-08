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
/-- cosmic (proper) time of comoving observers, measured from the Bang: dt = a dτ -/
def cosmicTime (w : World) (τ : ℝ) : ℝ := ∫ σ in (0:ℝ)..τ, w.a σ

def Result (w : World) : Prop :=
  (∀ τ : ℝ, cosmicTime w (-τ) = cosmicTime w τ) ∧
  (∀ τ : ℝ, 0 ≤ cosmicTime w τ) ∧
  (Continuous w.a →
    StrictAntiOn (cosmicTime w) (Set.Iic 0) ∧ StrictMonoOn (cosmicTime w) (Set.Ici 0))

-- @@ Proof
lemma ct_even (w : World) (h : Hypothesis w) (τ : ℝ) :
    cosmicTime w (-τ) = cosmicTime w τ := by
  unfold cosmicTime
  have h1 : ∀ σ, w.a σ = - w.a (-σ) := by
    intro σ
    have := h.1 σ
    linarith
  have hs : (∫ σ in τ..(0:ℝ), w.a σ) = -∫ σ in (0:ℝ)..τ, w.a σ :=
    intervalIntegral.integral_symm _ _
  calc (∫ σ in (0:ℝ)..(-τ), w.a σ) = ∫ σ in (0:ℝ)..(-τ), -w.a (-σ) :=
        intervalIntegral.integral_congr (fun σ _ => h1 σ)
    _ = -∫ σ in (0:ℝ)..(-τ), w.a (-σ) := intervalIntegral.integral_neg
    _ = -∫ σ in τ..(0:ℝ), w.a σ := by
        rw [intervalIntegral.integral_comp_neg, neg_neg, neg_zero]
    _ = ∫ σ in (0:ℝ)..τ, w.a σ := by rw [hs, neg_neg]

lemma ct_nonneg_pos (w : World) (τ : ℝ) (hτ : 0 ≤ τ) : 0 ≤ cosmicTime w τ := by
  unfold cosmicTime
  refine intervalIntegral.integral_nonneg hτ (fun u hu => ?_)
  rcases eq_or_lt_of_le hu.1 with h0 | h0
  · subst h0
    simp [w.a_bang]
  · exact le_of_lt (w.a_pos u h0)

lemma ct_nonneg (w : World) (h : Hypothesis w) (τ : ℝ) : 0 ≤ cosmicTime w τ := by
  by_cases hτ : 0 ≤ τ
  · exact ct_nonneg_pos w τ hτ
  · have := ct_nonneg_pos w (-τ) (by linarith)
    rw [← ct_even w h τ]
    exact this

lemma ct_strictMonoOn (w : World) (hc : Continuous w.a) :
    StrictMonoOn (cosmicTime w) (Set.Ici 0) := by
  intro x hx y hy hxy
  have hx' : (0:ℝ) ≤ x := hx
  have i1 : IntervalIntegrable w.a MeasureTheory.volume 0 x := hc.intervalIntegrable _ _
  have i2 : IntervalIntegrable w.a MeasureTheory.volume x y := hc.intervalIntegrable _ _
  have hadd := intervalIntegral.integral_add_adjacent_intervals i1 i2
  have hpos : 0 < ∫ σ in x..y, w.a σ :=
    intervalIntegral.intervalIntegral_pos_of_pos_on i2
      (fun σ hσ => w.a_pos σ (lt_of_le_of_lt hx' hσ.1)) hxy
  unfold cosmicTime
  linarith

lemma ct_strictAntiOn (w : World) (h : Hypothesis w) (hc : Continuous w.a) :
    StrictAntiOn (cosmicTime w) (Set.Iic 0) := by
  intro x hx y hy hxy
  have hy' : y ≤ 0 := hy
  have hm := ct_strictMonoOn w hc (Set.mem_Ici.mpr (show (0:ℝ) ≤ -y by linarith))
    (Set.mem_Ici.mpr (show (0:ℝ) ≤ -x by linarith)) (show -y < -x by linarith)
  have e1 := ct_even w h x
  have e2 := ct_even w h y
  linarith

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  exact ⟨ct_even w h, ct_nonneg w h,
    fun hc => ⟨ct_strictAntiOn w h hc, ct_strictMonoOn w hc⟩⟩

/-- a bouncing (mirror-even) scale factor a(τ) = τ² -/
def wSq : World :=
  { wBounce with
    a := fun τ => τ ^ 2
    a_bang := by norm_num
    a_pos := fun _ h => pow_pos h 2 }

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨wSq, fun hR => ?_⟩
  have h := hR.2.1 (-1)
  have hc : cosmicTime wSq (-1) = -1 / 3 := by
    unfold cosmicTime
    show (∫ σ in (0:ℝ)..(-1), σ ^ 2) = -1 / 3
    rw [integral_pow]
    norm_num
  linarith
