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
/-- The neutral strange-quark-matter energies cover the whole nuclear band: for every bound
nucleus `(Z, A)` and every energy `E` from the ⁵⁶Fe value up to `nucE Z A`, some neutral
composition with strange quarks has energy per baryon exactly `E`. -/
def Result (w : World) : Prop :=
  ∀ Z A, w.bound Z A → ∀ E : ℝ, w.nucE 26 56 ≤ E → E ≤ w.nucE Z A →
    ∃ yu yd ys ye, Neutral yu yd ys ye ∧ 0 < ys ∧ w.quarkE yu yd ys ye = E

-- @@ Proof
lemma neutral_mix {a b c d a' b' c' d' t : ℝ} (h : Neutral a b c d) (h' : Neutral a' b' c' d')
    (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    Neutral ((1-t)*a + t*a') ((1-t)*b + t*b') ((1-t)*c + t*c') ((1-t)*d + t*d') := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := h'
  have hs : 0 ≤ 1 - t := by linarith
  refine ⟨add_nonneg (mul_nonneg hs h1) (mul_nonneg t0 k1),
    add_nonneg (mul_nonneg hs h2) (mul_nonneg t0 k2),
    add_nonneg (mul_nonneg hs h3) (mul_nonneg t0 k3),
    add_nonneg (mul_nonneg hs h4) (mul_nonneg t0 k4), ?_, ?_⟩
  · linear_combination (1-t)*h5 + t*k5
  · linear_combination (1-t)*h6 + t*k6

/-- Energy along the straight mixing line between a strange composition and a non-strange one. -/
def mixE (w : World) (yu yd ys ye au ad ae t : ℝ) : ℝ :=
  w.quarkE ((1-t)*yu + t*au) ((1-t)*yd + t*ad) ((1-t)*ys + t*0) ((1-t)*ye + t*ae)

lemma crossing (w : World) {yu yd ys ye au ad ae E : ℝ} (hn : Neutral yu yd ys ye)
    (hys : 0 < ys) (ha : Neutral au ad 0 ae) (hlo : w.quarkE yu yd ys ye ≤ E)
    (hhi : E < w.quarkE au ad 0 ae) :
    ∃ a b c d, Neutral a b c d ∧ 0 < c ∧ w.quarkE a b c d = E := by
  have hp : Continuous (fun t : ℝ =>
      ((1-t)*yu + t*au, (1-t)*yd + t*ad, (1-t)*ys + t*0, (1-t)*ye + t*ae)) := by
    fun_prop
  have hc : Continuous (mixE w yu yd ys ye au ad ae) := w.quarkE_cont.comp hp
  have h0 : mixE w yu yd ys ye au ad ae 0 = w.quarkE yu yd ys ye := by simp [mixE]
  have h1 : mixE w yu yd ys ye au ad ae 1 = w.quarkE au ad 0 ae := by simp [mixE]
  have hmem : E ∈ Set.Icc (mixE w yu yd ys ye au ad ae 0) (mixE w yu yd ys ye au ad ae 1) := by
    refine ⟨?_, ?_⟩
    · rw [h0]; exact hlo
    · rw [h1]; exact hhi.le
  obtain ⟨t, ⟨t0, t1⟩, ht⟩ := intermediate_value_Icc zero_le_one hc.continuousOn hmem
  have tlt : t < 1 := by
    rcases lt_or_eq_of_le t1 with h | h
    · exact h
    · subst h
      rw [h1] at ht
      linarith
  refine ⟨(1-t)*yu + t*au, (1-t)*yd + t*ad, (1-t)*ys + t*0, (1-t)*ye + t*ae,
    neutral_mix hn ha t0 t1, ?_, ht⟩
  rw [mul_zero, add_zero]
  exact mul_pos (by linarith) hys

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h Z A hb E hE1 hE2
  obtain ⟨yu, yd, ys, ye, hn, hys, hbelow, hstab⟩ := metastable w h
  obtain ⟨hA, hZ⟩ := w.bound_valid Z A hb
  exact crossing w hn hys (atom_neutral Z A hA hZ)
    ((hbelow 26 56 w.fe_bound).le.trans hE1) (lt_of_le_of_lt hE2 (hstab Z A hb))

/-- A world obeying all background axioms in which quark matter is flat at 940 MeV. -/
def flatWorld : World :=
  { nucE := fun _ _ => 930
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
      norm_num }

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨flatWorld, fun h => ?_⟩
  obtain ⟨_, _, _, _, _, _, heq⟩ :=
    h 26 56 flatWorld.fe_bound (flatWorld.nucE 26 56) (le_refl _) (le_refl _)
  change (940:ℝ) = 930 at heq
  norm_num at heq
