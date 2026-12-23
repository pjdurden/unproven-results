-- @@ Hyp
/-- Composition of bulk quark matter, per baryon, including electrons: `yu`, `yd`, `ys` are
up, down and strange quarks per baryon and `ye` is electrons per baryon. Bulk matter must be
electrically neutral. Quark charge per baryon is `(2 yu - yd - ys)/3`, so `ye` electrons
cancel it. Any composition of this kind has `ys ≤ 2`. -/
def Neutral (yu yd ys ye : ℝ) : Prop :=
  0 ≤ yu ∧ 0 ≤ yd ∧ 0 ≤ ys ∧ 0 ≤ ye ∧ yu + yd + ys = 3 ∧ 2 * yu - yd - ys = 3 * ye

lemma Neutral.ys_le_two {yu yd ys ye : ℝ} (h : Neutral yu yd ys ye) : ys ≤ 2 := by
  obtain ⟨_, h2, _, h4, h5, h6⟩ := h
  linarith

/-- A neutral atom `(Z, A)` has the flavour content `yu = (A+Z)/A`, `yd = (2A-Z)/A`, `ys = 0`,
`ye = Z/A`. This is a neutral composition. Strong interactions conserve flavour, so it is the
only quark matter an atom could turn into without weak interactions. -/
lemma atom_neutral (Z A : ℕ) (hA : 0 < A) (hZ : Z ≤ A) :
    Neutral (((A:ℝ) + Z) / A) ((2 * (A:ℝ) - Z) / A) 0 ((Z:ℝ) / A) := by
  have hA' : (0:ℝ) < A := by exact_mod_cast hA
  have hZ' : (Z:ℝ) ≤ A := by exact_mod_cast hZ
  have hne : (A:ℝ) ≠ 0 := ne_of_gt hA'
  refine ⟨by positivity, div_nonneg (by linarith) hA'.le, le_refl _, by positivity, ?_, ?_⟩
  · field_simp <;> ring
  · field_simp <;> ring

/-- The physical setting. All energies are energy per baryon (MeV) at zero pressure, and
quark matter is taken in the bulk limit (A → ∞, no surface or Coulomb terms).
* `bound Z A`: the nucleus `(Z, A)` exists. `nucE Z A` is its energy per baryon as a neutral
  atom.
* `quarkE yu yd ys ye`: energy per baryon of bulk deconfined quark matter with that
  composition. It is continuous, so it cannot jump just because a trace of strangeness is
  added.
The fields hold only established facts and standard background assumptions:
* ⁵⁶Fe is the lowest-energy nucleus.
* Neutral two-flavour (u,d) quark matter is above iron (Bodmer–Witten background premise).
* No atom is unstable to flavour-preserving (strong-interaction) deconfinement.
No assumption is made about neutral matter that contains strange quarks. -/
structure World : Type where
  nucE : ℕ → ℕ → ℝ
  nucE_pos : ∀ Z A, 0 < nucE Z A
  bound : ℕ → ℕ → Prop
  fe_bound : bound 26 56
  bound_valid : ∀ Z A, bound Z A → 0 < A ∧ Z ≤ A
  fe_min : ∀ Z A, bound Z A → nucE 26 56 ≤ nucE Z A
  quarkE : ℝ → ℝ → ℝ → ℝ → ℝ
  quarkE_cont : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => quarkE p.1 p.2.1 p.2.2.1 p.2.2.2)
  quarkE_pos : ∀ yu yd ys ye, Neutral yu yd ys ye → 0 < quarkE yu yd ys ye
  ud_unstable : ∀ yu yd ye, Neutral yu yd 0 ye → nucE 26 56 < quarkE yu yd 0 ye
  atom_stable : ∀ Z A, bound Z A →
    nucE Z A < quarkE (((A:ℝ) + Z) / A) ((2 * (A:ℝ) - Z) / A) 0 ((Z:ℝ) / A)

/-- Bodmer–Witten hypothesis. The equilibrium ground state of neutral bulk quark matter is the
energy-minimising neutral composition, which is β-equilibrium. It lies strictly below ⁵⁶Fe,
so it is the true ground state of baryonic matter. -/
def Hypothesis (w : World) : Prop :=
  ∃ yu yd ys ye, Neutral yu yd ys ye ∧
    (∀ a b c d, Neutral a b c d → w.quarkE yu yd ys ye ≤ w.quarkE a b c d) ∧
    w.quarkE yu yd ys ye < w.nucE 26 56

/-- Consequence: the ground state contains strange quarks and lies strictly below every
nucleus. Every atom is still stable against strong (flavour-preserving) conversion. Reaching
the ground state therefore needs weak flavour changes, so every nucleus is only metastable. -/
theorem metastable (w : World) (h : Hypothesis w) :
    ∃ yu yd ys ye, Neutral yu yd ys ye ∧ 0 < ys ∧
      (∀ Z A, w.bound Z A → w.quarkE yu yd ys ye < w.nucE Z A) ∧
      (∀ Z A, w.bound Z A →
        w.nucE Z A < w.quarkE (((A:ℝ) + Z) / A) ((2 * (A:ℝ) - Z) / A) 0 ((Z:ℝ) / A)) := by
  obtain ⟨yu, yd, ys, ye, hn, _, hlt⟩ := h
  refine ⟨yu, yd, ys, ye, hn, ?_, fun Z A hb => lt_of_lt_of_le hlt (w.fe_min Z A hb),
    fun Z A hb => w.atom_stable Z A hb⟩
  by_contra hc
  have hys : ys = 0 := le_antisymm (not_lt.mp hc) hn.2.2.1
  subst hys
  exact absurd hlt (not_lt.mpr (w.ud_unstable _ _ _ hn).le)

theorem sat : ∃ w, Hypothesis w := by
  refine ⟨{ nucE := fun _ _ => 930
            nucE_pos := fun _ _ => by norm_num
            bound := fun Z A => 0 < A ∧ Z ≤ A
            fe_bound := ⟨by norm_num, by norm_num⟩
            bound_valid := fun _ _ h => h
            fe_min := fun _ _ _ => le_refl _
            quarkE := fun _ _ ys _ => 940 - 30 * ys
            quarkE_cont := by
              show Continuous (fun p : ℝ × ℝ × ℝ × ℝ => (940:ℝ) - 30 * p.2.2.1)
              fun_prop
            quarkE_pos := fun _ _ ys _ h => by
              have := h.ys_le_two
              show (0:ℝ) < 940 - 30 * ys
              linarith
            ud_unstable := fun _ _ _ _ => by
              show (930:ℝ) < 940 - 30 * 0
              norm_num
            atom_stable := fun _ _ _ => by
              show (930:ℝ) < 940 - 30 * 0
              norm_num }, ?_⟩
  refine ⟨1, 0, 2, 0,
    ⟨by norm_num, le_refl _, by norm_num, le_refl _, by norm_num, by norm_num⟩, ?_, ?_⟩
  · intro a b c d hn
    have := hn.ys_le_two
    show (940:ℝ) - 30 * 2 ≤ 940 - 30 * c
    linarith
  · show (940:ℝ) - 30 * 2 < 930
    norm_num

theorem notAlways : ∃ w, ¬ Hypothesis w := by
  refine ⟨{ nucE := fun _ _ => 930
            nucE_pos := fun _ _ => by norm_num
            bound := fun Z A => 0 < A ∧ Z ≤ A
            fe_bound := ⟨by norm_num, by norm_num⟩
            bound_valid := fun _ _ h => h
            fe_min := fun _ _ _ => le_refl _
            quarkE := fun _ _ _ _ => 940
            quarkE_cont := by
              show Continuous (fun _ : ℝ × ℝ × ℝ × ℝ => (940:ℝ))
              exact continuous_const
            quarkE_pos := fun _ _ _ _ _ => by
              show (0:ℝ) < 940
              norm_num
            ud_unstable := fun _ _ _ _ => by
              show (930:ℝ) < 940
              norm_num
            atom_stable := fun _ _ _ => by
              show (930:ℝ) < 940
              norm_num }, ?_⟩
  rintro ⟨_, _, _, _, _, _, hlt⟩
  change (940:ℝ) < 930 at hlt
  norm_num at hlt

-- @@ Stmt
/-- Energy per baryon of quark matter at a packed composition `(yu, yd, ys, ye)`. -/
def Q (w : World) (p : ℝ × ℝ × ℝ × ℝ) : ℝ := w.quarkE p.1 p.2.1 p.2.2.1 p.2.2.2

/-- A packed composition is electrically neutral. -/
def NeutralP (p : ℝ × ℝ × ℝ × ℝ) : Prop := Neutral p.1 p.2.1 p.2.2.1 p.2.2.2

/-- Flavour content of the neutral atom `(Z, A)`. -/
def atomPt (Z A : ℕ) : ℝ × ℝ × ℝ × ℝ :=
  (((A:ℝ) + Z) / A, (2 * (A:ℝ) - Z) / A, 0, (Z:ℝ) / A)

/-- `m` is a ground state of neutral bulk quark matter: it is neutral and minimises the energy
over all neutral compositions. -/
def IsGround (w : World) (m : ℝ × ℝ × ℝ × ℝ) : Prop :=
  NeutralP m ∧ ∀ q, NeutralP q → Q w m ≤ Q w q

/-- Every continuous neutral path from an atom's flavour content to a ground state of neutral
quark matter passes, strictly inside, through a composition with strange quarks whose energy
per baryon equals that of ⁵⁶Fe. -/
def Result (w : World) : Prop :=
  ∀ Z A, w.bound Z A → ∀ γ : ℝ → ℝ × ℝ × ℝ × ℝ,
    ContinuousOn γ (Set.Icc (0:ℝ) 1) →
    (∀ t ∈ Set.Icc (0:ℝ) 1, NeutralP (γ t)) →
    γ 0 = atomPt Z A → IsGround w (γ 1) →
    ∃ t ∈ Set.Ioo (0:ℝ) 1, Q w (γ t) = w.nucE 26 56 ∧ 0 < (γ t).2.2.1

-- @@ Proof
theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h Z A hb γ hγc hγn h0 hg
  obtain ⟨a, b, c, d, hn, _, hlt⟩ := h
  have h1 : Q w (γ 1) < w.nucE 26 56 := lt_of_le_of_lt (hg.2 (a, b, c, d) hn) hlt
  have h0' : w.nucE 26 56 < Q w (γ 0) := by
    rw [h0]
    exact lt_of_le_of_lt (w.fe_min Z A hb) (w.atom_stable Z A hb)
  have hcont : ContinuousOn (Q w ∘ γ) (Set.Icc 0 1) :=
    (show Continuous (Q w) from w.quarkE_cont).comp_continuousOn hγc
  obtain ⟨t, ht, heq⟩ := intermediate_value_Icc' zero_le_one hcont ⟨h1.le, h0'.le⟩
  have heq' : Q w (γ t) = w.nucE 26 56 := heq
  refine ⟨t, ⟨?_, ?_⟩, heq', ?_⟩
  · rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h] at heq'
      linarith
    · exact h
  · rcases eq_or_lt_of_le ht.2 with h | h
    · rw [h] at heq'
      linarith
    · exact h
  · by_contra hc
    have hn' := hγn t ht
    have hs : (γ t).2.2.1 = 0 := le_antisymm (not_lt.mp hc) hn'.2.2.1
    have hn'' : Neutral (γ t).1 (γ t).2.1 0 (γ t).2.2.2 := by
      have hx := hn'
      unfold NeutralP at hx
      rw [hs] at hx
      exact hx
    have hu := w.ud_unstable _ _ _ hn''
    unfold Q at heq'
    rw [hs] at heq'
    linarith

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨{ nucE := fun _ _ => 930
            nucE_pos := fun _ _ => by norm_num
            bound := fun Z A => 0 < A ∧ Z ≤ A
            fe_bound := ⟨by norm_num, by norm_num⟩
            bound_valid := fun _ _ h => h
            fe_min := fun _ _ _ => le_refl _
            quarkE := fun _ _ _ _ => 940
            quarkE_cont := by
              show Continuous (fun _ : ℝ × ℝ × ℝ × ℝ => (940:ℝ))
              exact continuous_const
            quarkE_pos := fun _ _ _ _ _ => by
              show (0:ℝ) < 940
              norm_num
            ud_unstable := fun _ _ _ _ => by
              show (930:ℝ) < 940
              norm_num
            atom_stable := fun _ _ _ => by
              show (930:ℝ) < 940
              norm_num }, ?_⟩
  intro hR
  have hN : NeutralP (atomPt 26 56) := atom_neutral 26 56 (by norm_num) (by norm_num)
  obtain ⟨t, _, heq, _⟩ := hR 26 56 ⟨by norm_num, by norm_num⟩ (fun _ => atomPt 26 56)
    continuousOn_const (fun _ _ => hN) rfl
    ⟨hN, fun _ _ => by
      show (940:ℝ) ≤ 940
      exact le_refl _⟩
  change (940:ℝ) = 930 at heq
  norm_num at heq
