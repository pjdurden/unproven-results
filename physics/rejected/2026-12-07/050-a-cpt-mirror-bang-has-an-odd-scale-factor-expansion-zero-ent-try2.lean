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
/-- Consequences of a CPT-mirror Bang for the expansion and for entropy:
* every even-order conformal-time derivative of the scale factor vanishes at the Bang
  (only odd powers of τ appear in its expansion; in particular a''(0) = 0),
* every odd-order derivative of the entropy vanishes at the Bang (dS/dτ = 0 there),
* the scale factor vanishes only at the Bang. -/
def Result (w : World) : Prop :=
  (∀ k : ℕ, iteratedDeriv (2 * k) w.a 0 = 0) ∧
  (∀ k : ℕ, iteratedDeriv (2 * k + 1) w.entropy 0 = 0) ∧
  (∀ τ : ℝ, w.a τ = 0 ↔ τ = 0)

-- @@ Proof
lemma iter_neg (f : ℝ → ℝ) (ε : ℝ) (h : ∀ x, f (-x) = ε * f x) :
    ∀ (n : ℕ) (x : ℝ), iteratedDeriv n f (-x) = ε * (-1) ^ n * iteratedDeriv n f x := by
  intro n
  induction n with
  | zero => intro x; simp [h]
  | succ n ih =>
    intro x
    have key : (fun y => iteratedDeriv n f (-y)) =
        fun y => ε * (-1) ^ n * iteratedDeriv n f y := funext ih
    have h2 : deriv (fun y => iteratedDeriv n f (-y)) x =
        deriv (fun y => ε * (-1) ^ n * iteratedDeriv n f y) x := by rw [key]
    rw [deriv_comp_neg, deriv_const_mul_field] at h2
    rw [iteratedDeriv_succ]
    linear_combination -h2

lemma iter_zero_of (f : ℝ → ℝ) (ε : ℝ) (h : ∀ x, f (-x) = ε * f x) (n : ℕ)
    (hc : ε * (-1) ^ n = -1) : iteratedDeriv n f 0 = 0 := by
  have := iter_neg f ε h n 0
  rw [neg_zero, hc] at this
  linarith

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  have ha : ∀ x, w.a (-x) = (-1) * w.a x := fun x => by rw [h.1]; ring
  have hs : ∀ x, w.entropy (-x) = 1 * w.entropy x := fun x => by rw [h.2.2]; ring
  refine ⟨fun k => ?_, fun k => ?_, fun τ => ?_⟩
  · exact iter_zero_of w.a (-1) ha (2 * k) (by rw [pow_mul]; norm_num)
  · exact iter_zero_of w.entropy 1 hs (2 * k + 1) (by rw [pow_succ, pow_mul]; norm_num)
  · constructor
    · intro h0
      rcases lt_trichotomy τ 0 with hl | he | hg
      · have := w.a_pos (-τ) (by linarith)
        rw [h.1] at this
        linarith
      · exact he
      · have := w.a_pos τ hg
        linarith
    · rintro rfl
      exact w.a_bang

/-- A universe frozen at zero size before the Bang: a(τ) = max(τ, 0). -/
def wRamp : World where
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
  a_bang := by simp
  a_pos := fun _ h => lt_max_of_lt_left h
  density := fun _ _ => 1
  density_nonneg := fun _ _ => zero_le_one
  entropy := fun _ => 0
  second_law := monotoneOn_const

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨wRamp, ?_⟩
  intro h
  have h1 : wRamp.a (-1) = 0 := by
    show max (-1 : ℝ) 0 = 0
    norm_num
  have := (h.2.2 (-1)).mp h1
  norm_num at this
