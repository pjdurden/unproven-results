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
/-- A smooth CPT-mirror Bang: the conformal expansion rate is mirror-symmetric, and the
conformal acceleration vanishes at the Bang (no comoving dust term in a(τ) = Aτ + Bτ²). -/
def Result (w : World) : Prop :=
  Differentiable ℝ w.a →
    (∀ τ : ℝ, deriv w.a (-τ) = deriv w.a τ) ∧
    (Differentiable ℝ (deriv w.a) → deriv (deriv w.a) 0 = 0)

-- @@ Proof
lemma deriv_even_of_odd (f : ℝ → ℝ) (hf : ∀ τ, f (-τ) = - f τ)
    (hd : Differentiable ℝ f) (τ : ℝ) : deriv f (-τ) = deriv f τ := by
  have h1 : HasDerivAt (f ∘ Neg.neg) (deriv f (-τ) * (-1)) τ :=
    HasDerivAt.comp τ (hd (-τ)).hasDerivAt (hasDerivAt_neg τ)
  have h2 : (f ∘ Neg.neg) = fun x => - f x := funext fun x => hf x
  rw [h2] at h1
  have h3 : HasDerivAt (fun x => - f x) (- deriv f τ) τ := (hd τ).hasDerivAt.neg
  have := h1.unique h3
  linarith

lemma deriv_zero_of_even (g : ℝ → ℝ) (hg : ∀ τ, g (-τ) = g τ)
    (hd : DifferentiableAt ℝ g 0) : deriv g 0 = 0 := by
  have hd' : HasDerivAt g (deriv g 0) (-0) := by
    rw [neg_zero]; exact hd.hasDerivAt
  have h1 : HasDerivAt (g ∘ Neg.neg) (deriv g 0 * (-1)) 0 :=
    HasDerivAt.comp (0 : ℝ) hd' (hasDerivAt_neg 0)
  have h2 : (g ∘ Neg.neg) = g := funext fun x => hg x
  rw [h2] at h1
  have := h1.deriv
  linarith

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h ha
  have hev : ∀ τ : ℝ, deriv w.a (-τ) = deriv w.a τ :=
    fun τ => deriv_even_of_odd w.a h.1 ha τ
  refine ⟨hev, fun hda => ?_⟩
  exact deriv_zero_of_even (deriv w.a) hev (hda 0)

/-- Radiation plus dust: a(τ) = τ + τ², the exact conformal-time Friedmann solution. -/
def wDust : World where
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
  a := fun τ => τ + τ ^ 2
  a_bang := by norm_num
  a_pos := fun τ h => by
    show 0 < τ + τ ^ 2
    have := sq_nonneg τ
    linarith
  density := fun _ _ => 1
  density_nonneg := fun _ _ => zero_le_one
  entropy := fun _ => 0
  second_law := monotoneOn_const

lemma dust_hasDeriv (x : ℝ) : HasDerivAt wDust.a (1 + 2 * x) x := by
  show HasDerivAt (fun τ : ℝ => τ + τ ^ 2) (1 + 2 * x) x
  have := (hasDerivAt_id' x).add (hasDerivAt_pow 2 x)
  convert this using 1
  norm_num

lemma dust_deriv2 : deriv (fun x : ℝ => 1 + 2 * x) 0 = 2 := by
  have := (((hasDerivAt_id' (0 : ℝ)).const_mul (2 : ℝ)).const_add (1 : ℝ)).deriv
  simpa using this

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨wDust, fun h => ?_⟩
  have hd1 : deriv wDust.a = fun x => 1 + 2 * x :=
    funext fun x => (dust_hasDeriv x).deriv
  have hdiff : Differentiable ℝ wDust.a := fun x => (dust_hasDeriv x).differentiableAt
  have hdiff2 : Differentiable ℝ (deriv wDust.a) := by
    rw [hd1]; fun_prop
  have h0 := (h hdiff).2 hdiff2
  rw [hd1, dust_deriv2] at h0
  norm_num at h0
