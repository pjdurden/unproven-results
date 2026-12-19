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
/-- net density of a species-weighted charge q at conformal time τ -/
def netCharge (w : World) (q : Fin w.n → ℝ) (τ : ℝ) : ℝ :=
  ∑ s, q s * w.density s τ

/-- net baryon number density -/
def baryonDensity (w : World) (τ : ℝ) : ℝ :=
  netCharge w (fun s => (w.baryon s : ℝ)) τ

/-- net lepton number density -/
def leptonDensity (w : World) (τ : ℝ) : ℝ :=
  netCharge w (fun s => (w.lepton s : ℝ)) τ

/-- net neutrino helicity density -/
def neutrinoHelicityDensity (w : World) (τ : ℝ) : ℝ :=
  netCharge w (fun s => if w.isNeutrino s = true then (w.helicity s : ℝ) else 0) τ

/-- rest-mass density -/
def massDensity (w : World) (τ : ℝ) : ℝ :=
  netCharge w w.mass τ

/-- Baryon, lepton and neutrino-helicity densities are odd in conformal time (the pre-Bang
branch carries the opposite asymmetries), the rest-mass density is even, and at the Bang the
universe is exactly baryon-, lepton- and neutrino-helicity-neutral. -/
def Result (w : World) : Prop :=
  (∀ τ : ℝ, baryonDensity w (-τ) = - baryonDensity w τ) ∧
  (∀ τ : ℝ, leptonDensity w (-τ) = - leptonDensity w τ) ∧
  (∀ τ : ℝ, neutrinoHelicityDensity w (-τ) = - neutrinoHelicityDensity w τ) ∧
  (∀ τ : ℝ, massDensity w (-τ) = massDensity w τ) ∧
  baryonDensity w 0 = 0 ∧ leptonDensity w 0 = 0 ∧ neutrinoHelicityDensity w 0 = 0

-- @@ Proof
lemma charge_odd (w : World) (h : Hypothesis w) (q : Fin w.n → ℝ)
    (hq : ∀ s, q (w.conj s) = - q s) (τ : ℝ) :
    netCharge w q (-τ) = - netCharge w q τ := by
  have hinv : Function.Involutive w.conj := w.conj_invol
  unfold netCharge
  calc ∑ s, q s * w.density s (-τ)
      = ∑ t, q (w.conj t) * w.density t τ := by
        apply Fintype.sum_bijective w.conj hinv.bijective
        intro s
        simp only [h.2.1 s τ, w.conj_invol]
    _ = ∑ t, -(q t * w.density t τ) := by
        refine Finset.sum_congr rfl (fun t _ => ?_)
        rw [hq t]
        ring
    _ = -∑ t, q t * w.density t τ := by
        rw [Finset.sum_neg_distrib]

lemma mass_even (w : World) (h : Hypothesis w) (τ : ℝ) :
    massDensity w (-τ) = massDensity w τ := by
  have hinv : Function.Involutive w.conj := w.conj_invol
  unfold massDensity netCharge
  apply Fintype.sum_bijective w.conj hinv.bijective
  intro s
  simp only [h.2.1 s τ, w.mass_conj]

lemma odd_zero (f : ℝ → ℝ) (hf : ∀ τ, f (-τ) = - f τ) : f 0 = 0 := by
  have h0 := hf 0
  rw [neg_zero] at h0
  linarith

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  have hB : ∀ τ : ℝ, baryonDensity w (-τ) = - baryonDensity w τ := by
    intro τ
    unfold baryonDensity
    apply charge_odd w h
    intro s
    simp only [w.baryon_conj, Rat.cast_neg]
  have hL : ∀ τ : ℝ, leptonDensity w (-τ) = - leptonDensity w τ := by
    intro τ
    unfold leptonDensity
    apply charge_odd w h
    intro s
    simp only [w.lepton_conj, Rat.cast_neg]
  have hN : ∀ τ : ℝ, neutrinoHelicityDensity w (-τ) = - neutrinoHelicityDensity w τ := by
    intro τ
    unfold neutrinoHelicityDensity
    apply charge_odd w h
    intro s
    by_cases hn : w.isNeutrino s = true
    · simp [w.neutrino_conj, w.helicity_conj, hn]
    · simp [w.neutrino_conj, hn]
  exact ⟨hB, hL, hN, mass_even w h,
    odd_zero (baryonDensity w) hB, odd_zero (leptonDensity w) hL,
    odd_zero (neutrinoHelicityDensity w) hN⟩

/-- A universe with matter only after the Bang and nothing before it. -/
def wTilt : World where
  n := 1
  conj := fun s => s
  conj_invol := fun _ => rfl
  mass := fun _ => 1
  mass_nonneg := fun _ => zero_le_one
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
  density := fun _ τ => if 0 < τ then 1 else 0
  density_nonneg := fun _ τ => by by_cases hτ : 0 < τ <;> simp [hτ]
  entropy := fun _ => 0
  second_law := monotoneOn_const

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨wTilt, fun hR => ?_⟩
  have e : ∀ τ : ℝ, massDensity wTilt τ = (if 0 < τ then (1 : ℝ) else 0) := by
    intro τ
    show (∑ s : Fin 1, (1 : ℝ) * (if 0 < τ then (1 : ℝ) else 0)) = _
    rw [Fin.sum_univ_one, one_mul]
  have h1 := hR.2.2.2.1 1
  rw [e, e] at h1
  norm_num at h1
