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
/-- Net density of a conserved additive charge `q` (e.g. baryon or lepton number) at conformal time τ. -/
def netCharge (w : World) (q : Fin w.n → ℚ) (τ : ℝ) : ℝ :=
  ∑ s, (q s : ℝ) * w.density s τ

def Result (w : World) : Prop :=
  (∀ τ : ℝ, netCharge w w.baryon (-τ) = - netCharge w w.baryon τ) ∧
  (∀ τ : ℝ, netCharge w w.lepton (-τ) = - netCharge w w.lepton τ) ∧
  netCharge w w.baryon 0 = 0 ∧
  netCharge w w.lepton 0 = 0 ∧
  (∀ τ : ℝ, w.entropy 0 ≤ w.entropy τ) ∧
  AntitoneOn w.entropy (Set.Iic 0)

-- @@ Proof
theorem charge_odd (w : World) (q : Fin w.n → ℚ) (hq : ∀ s, q (w.conj s) = - q s)
    (hd : ∀ (s : Fin w.n) (τ : ℝ), w.density s (-τ) = w.density (w.conj s) τ) (τ : ℝ) :
    netCharge w q (-τ) = - netCharge w q τ := by
  unfold netCharge
  have hinv : Function.Involutive w.conj := w.conj_invol
  have key : ∀ s, (q s : ℝ) * w.density s (-τ)
      = -((q (w.conj s) : ℝ) * w.density (w.conj s) τ) := by
    intro s
    rw [hd, hq]
    push_cast
    ring
  simp_rw [key]
  rw [Finset.sum_neg_distrib]
  congr 1
  exact Fintype.sum_bijective w.conj hinv.bijective _ _ (fun s => rfl)

theorem charge_zero (w : World) (q : Fin w.n → ℚ) (hq : ∀ s, q (w.conj s) = - q s)
    (hd : ∀ (s : Fin w.n) (τ : ℝ), w.density s (-τ) = w.density (w.conj s) τ) :
    netCharge w q 0 = 0 := by
  have h := charge_odd w q hq hd 0
  rw [neg_zero] at h
  linarith

theorem entropy_min (w : World) (he : ∀ τ : ℝ, w.entropy (-τ) = w.entropy τ) (τ : ℝ) :
    w.entropy 0 ≤ w.entropy τ := by
  rcases le_total 0 τ with h | h
  · exact w.second_law (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h) h
  · have h1 : w.entropy 0 ≤ w.entropy (-τ) :=
      w.second_law (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (neg_nonneg.mpr h))
        (neg_nonneg.mpr h)
    rw [he] at h1
    exact h1

theorem entropy_antitone (w : World) (he : ∀ τ : ℝ, w.entropy (-τ) = w.entropy τ) :
    AntitoneOn w.entropy (Set.Iic 0) := by
  intro x hx y hy hxy
  have hx' : (0:ℝ) ≤ -x := neg_nonneg.mpr (Set.mem_Iic.mp hx)
  have hy' : (0:ℝ) ≤ -y := neg_nonneg.mpr (Set.mem_Iic.mp hy)
  have h := w.second_law (Set.mem_Ici.mpr hy') (Set.mem_Ici.mpr hx') (neg_le_neg hxy)
  rw [he, he] at h
  exact h

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨-, hd, he⟩
  exact ⟨charge_odd w w.baryon w.baryon_conj hd,
    charge_odd w w.lepton w.lepton_conj hd,
    charge_zero w w.baryon w.baryon_conj hd,
    charge_zero w w.lepton w.lepton_conj hd,
    entropy_min w he,
    entropy_antitone w he⟩

/-- A universe obeying the second law after the Bang, with entropy still falling before it. -/
def wArrow : World where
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
  entropy := fun τ => τ
  second_law := fun _ _ _ _ h => h

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨wArrow, ?_⟩
  rintro ⟨-, -, -, -, h, -⟩
  have h1 := h (-1)
  norm_num [wArrow] at h1
