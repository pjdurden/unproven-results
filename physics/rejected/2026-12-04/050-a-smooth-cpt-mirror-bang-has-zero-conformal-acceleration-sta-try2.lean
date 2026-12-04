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
def Result (w : World) : Prop :=
  (Differentiable ℝ w.a → Differentiable ℝ (deriv w.a) → deriv (deriv w.a) 0 = 0) ∧
  (Differentiable ℝ w.entropy → deriv w.entropy 0 = 0) ∧
  (∀ s : Fin w.n, w.conj s = s → Differentiable ℝ (w.density s) →
      deriv (w.density s) 0 = 0)

-- @@ Proof
lemma deriv_even_of_odd {f : ℝ → ℝ} (hodd : ∀ x, f (-x) = - f x)
    (hf : Differentiable ℝ f) (x : ℝ) : deriv f (-x) = deriv f x := by
  have h1 : HasDerivAt (fun y => f (-y)) (deriv f (-x) * (-1)) x :=
    HasDerivAt.comp x (hf (-x)).hasDerivAt ((hasDerivAt_id' x).neg)
  have h2 : HasDerivAt (fun y => f (-y)) (-(deriv f x)) x := by
    have hfun : (fun y => f (-y)) = fun y => - f y := funext hodd
    rw [hfun]
    exact (hf x).hasDerivAt.neg
  have := h1.unique h2
  linarith

lemma deriv_odd_of_even {g : ℝ → ℝ} (hev : ∀ x, g (-x) = g x)
    (hg : Differentiable ℝ g) (x : ℝ) : deriv g (-x) = - deriv g x := by
  have h1 : HasDerivAt (fun y => g (-y)) (deriv g (-x) * (-1)) x :=
    HasDerivAt.comp x (hg (-x)).hasDerivAt ((hasDerivAt_id' x).neg)
  have h2 : HasDerivAt (fun y => g (-y)) (deriv g x) x := by
    have hfun : (fun y => g (-y)) = g := funext hev
    rw [hfun]
    exact (hg x).hasDerivAt
  have := h1.unique h2
  linarith

lemma deriv_zero_of_even {g : ℝ → ℝ} (hev : ∀ x, g (-x) = g x)
    (hg : Differentiable ℝ g) : deriv g 0 = 0 := by
  have := deriv_odd_of_even hev hg 0
  rw [neg_zero] at this
  linarith

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  refine ⟨fun hA hA2 => ?_, fun hS => ?_, fun s hs hD => ?_⟩
  · have hev : ∀ x, deriv w.a (-x) = deriv w.a x := deriv_even_of_odd h.1 hA
    exact deriv_zero_of_even hev hA2
  · exact deriv_zero_of_even h.2.2 hS
  · refine deriv_zero_of_even (fun x => ?_) hD
    rw [h.2.1 s x, hs]

/-- A radiation-plus-dust shaped universe: a(τ) = τ + τ². -/
def wTilt : World where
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
  a := fun τ => τ + τ * τ
  a_bang := by norm_num
  a_pos := fun _ h => add_pos h (mul_pos h h)
  density := fun _ _ => 1
  density_nonneg := fun _ _ => zero_le_one
  entropy := fun _ => 0
  second_law := monotoneOn_const

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨wTilt, fun h => ?_⟩
  have hd : deriv wTilt.a = fun x : ℝ => 1 + 2 * x := by
    funext x
    exact ((hasDerivAt_id' x).add ((hasDerivAt_id' x).mul (hasDerivAt_id' x))).deriv.trans
      (by ring)
  have hdiff : Differentiable ℝ wTilt.a := by
    intro x
    exact ((hasDerivAt_id' x).add ((hasDerivAt_id' x).mul (hasDerivAt_id' x))).differentiableAt
  have hdiff2 : Differentiable ℝ (deriv wTilt.a) := by
    rw [hd]
    intro x
    exact ((hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_id' x).const_mul (2 : ℝ))).differentiableAt
  have h2 : deriv (fun x : ℝ => 1 + 2 * x) 0 = 2 :=
    ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add ((hasDerivAt_id' (0 : ℝ)).const_mul (2 : ℝ))).deriv.trans
      (by ring)
  have h0 := h.1 hdiff hdiff2
  rw [hd] at h0
  linarith [h0, h2]
