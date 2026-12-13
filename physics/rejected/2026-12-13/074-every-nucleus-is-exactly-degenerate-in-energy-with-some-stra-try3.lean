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
/-- For every bound nucleus there is a neutral bulk quark composition, containing strange
quarks, whose energy per baryon equals that of the nucleus exactly. -/
def Result (w : World) : Prop :=
  ∀ Z A, w.bound Z A → ∃ yu yd ys ye, Neutral yu yd ys ye ∧ 0 < ys ∧
    w.quarkE yu yd ys ye = w.nucE Z A

-- @@ Proof
lemma Neutral.mix {a b c d a' b' c' d' t : ℝ} (h : Neutral a b c d) (h' : Neutral a' b' c' d')
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Neutral ((1 - t) * a + t * a') ((1 - t) * b + t * b') ((1 - t) * c + t * c')
      ((1 - t) * d + t * d') := by
  unfold Neutral at h h' ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨h1', h2', h3', h4', h5', h6'⟩ := h'
  have hs : 0 ≤ 1 - t := by linarith
  refine ⟨add_nonneg (mul_nonneg hs h1) (mul_nonneg ht0 h1'),
    add_nonneg (mul_nonneg hs h2) (mul_nonneg ht0 h2'),
    add_nonneg (mul_nonneg hs h3) (mul_nonneg ht0 h3'),
    add_nonneg (mul_nonneg hs h4) (mul_nonneg ht0 h4'), ?_, ?_⟩
  · linear_combination (1 - t) * h5 + t * h5'
  · linear_combination (1 - t) * h6 + t * h6'

lemma crossing (q : ℝ → ℝ → ℝ → ℝ → ℝ)
    (hq : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => q p.1 p.2.1 p.2.2.1 p.2.2.2))
    {a b c d a' b' c' d' E : ℝ} (h : Neutral a b c d) (h' : Neutral a' b' c' d')
    (hc : c = 0) (hc' : 0 < c') (h0 : E < q a b c d) (h1 : q a' b' c' d' < E) :
    ∃ yu yd ys ye, Neutral yu yd ys ye ∧ 0 < ys ∧ q yu yd ys ye = E := by
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun t => q ((1 - t) * a + t * a') ((1 - t) * b + t * b')
      ((1 - t) * c + t * c') ((1 - t) * d + t * d') := ⟨_, rfl⟩
  have hpath : Continuous (fun t : ℝ => ((1 - t) * a + t * a', (1 - t) * b + t * b',
      (1 - t) * c + t * c', (1 - t) * d + t * d')) := by
    fun_prop
  have hcont : Continuous F := by
    rw [hF]
    exact hq.comp hpath
  have F0 : F 0 = q a b c d := by
    rw [hF]
    simp
  have F1 : F 1 = q a' b' c' d' := by
    rw [hF]
    simp
  obtain ⟨t, ⟨ht0, ht1⟩, hFt⟩ :=
    intermediate_value_Icc' (by norm_num : (0:ℝ) ≤ 1) hcont.continuousOn
      (Set.mem_Icc.mpr ⟨F1.le.trans h1.le, h0.le.trans F0.ge⟩)
  have htpos : 0 < t := by
    rcases ht0.lt_or_eq with hlt | heq
    · exact hlt
    · rw [← heq, F0] at hFt
      linarith
  refine ⟨(1 - t) * a + t * a', (1 - t) * b + t * b', (1 - t) * c + t * c',
    (1 - t) * d + t * d', Neutral.mix h h' ht0 ht1, ?_, ?_⟩
  · rw [hc, mul_zero, zero_add]
    exact mul_pos htpos hc'
  · rw [hF] at hFt
    exact hFt

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h Z A hb
  obtain ⟨gu, gd, gs, ge, hn, hgs, hbelow, _⟩ := metastable w h
  obtain ⟨hA, hZ⟩ := w.bound_valid Z A hb
  exact crossing w.quarkE w.quarkE_cont (atom_neutral Z A hA hZ) hn rfl hgs
    (w.atom_stable Z A hb) (hbelow Z A hb)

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
              norm_num }, fun hR => ?_⟩
  obtain ⟨_, _, _, _, _, _, heq⟩ := hR 26 56 (World.fe_bound _)
  change (940:ℝ) = 930 at heq
  norm_num at heq
