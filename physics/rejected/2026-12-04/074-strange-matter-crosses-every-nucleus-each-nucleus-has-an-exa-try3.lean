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
/-- A composition `(yu, yd, ys, ye)` packed as a point of ℝ⁴. -/
def NeutralP (p : ℝ × ℝ × ℝ × ℝ) : Prop := Neutral p.1 p.2.1 p.2.2.1 p.2.2.2

/-- Energy per baryon of bulk quark matter at a packed composition. -/
def E (w : World) (p : ℝ × ℝ × ℝ × ℝ) : ℝ := w.quarkE p.1 p.2.1 p.2.2.1 p.2.2.2

/-- Flavour content of the neutral atom `(Z, A)`. -/
def atomComp (Z A : ℕ) : ℝ × ℝ × ℝ × ℝ :=
  (((A:ℝ) + Z) / A, (2 * (A:ℝ) - Z) / A, 0, (Z:ℝ) / A)

/-- Straight-line mixture `t·p + (1-t)·q` of two compositions. -/
def mixC (t : ℝ) (p q : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (t * p.1 + (1 - t) * q.1, t * p.2.1 + (1 - t) * q.2.1,
   t * p.2.2.1 + (1 - t) * q.2.2.1, t * p.2.2.2 + (1 - t) * q.2.2.2)

/-- One neutral composition `q` exists such that, for every bound nucleus, a strictly
intermediate mixture of the nucleus's flavour content with `q` is neutral, has positive
strangeness, and has exactly the nucleus's energy per baryon. -/
def Result (w : World) : Prop :=
  ∃ q : ℝ × ℝ × ℝ × ℝ, NeutralP q ∧
    ∀ Z A, w.bound Z A → ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      NeutralP (mixC t (atomComp Z A) q) ∧
      0 < (mixC t (atomComp Z A) q).2.2.1 ∧
      E w (mixC t (atomComp Z A) q) = w.nucE Z A

-- @@ Proof
lemma neutral_mix {p q : ℝ × ℝ × ℝ × ℝ} {t : ℝ} (hp : NeutralP p) (hq : NeutralP q)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : NeutralP (mixC t p q) := by
  obtain ⟨p1, p2, p3, p4⟩ := p
  obtain ⟨q1, q2, q3, q4⟩ := q
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hp
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hq
  have hs : 0 ≤ 1 - t := by linarith
  show Neutral (t * p1 + (1 - t) * q1) (t * p2 + (1 - t) * q2) (t * p3 + (1 - t) * q3)
    (t * p4 + (1 - t) * q4)
  refine ⟨add_nonneg (mul_nonneg ht0 a1) (mul_nonneg hs b1),
    add_nonneg (mul_nonneg ht0 a2) (mul_nonneg hs b2),
    add_nonneg (mul_nonneg ht0 a3) (mul_nonneg hs b3),
    add_nonneg (mul_nonneg ht0 a4) (mul_nonneg hs b4), ?_, ?_⟩
  · linear_combination t * a5 + (1 - t) * b5
  · linear_combination t * a6 + (1 - t) * b6

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  obtain ⟨yu, yd, ys, ye, hn, hys, hbelow, hatom⟩ := metastable w h
  refine ⟨(yu, yd, ys, ye), hn, ?_⟩
  intro Z A hb
  obtain ⟨hA, hZ⟩ := w.bound_valid Z A hb
  have hP : NeutralP (atomComp Z A) := atom_neutral Z A hA hZ
  have hq : NeutralP ((yu, yd, ys, ye) : ℝ × ℝ × ℝ × ℝ) := hn
  have hm : Continuous (fun t : ℝ => mixC t (atomComp Z A) (yu, yd, ys, ye)) := by
    unfold mixC
    fun_prop
  have hcont : Continuous (fun t : ℝ => E w (mixC t (atomComp Z A) (yu, yd, ys, ye))) :=
    w.quarkE_cont.comp hm
  have h0 : E w (mixC 0 (atomComp Z A) (yu, yd, ys, ye)) = w.quarkE yu yd ys ye := by
    simp only [E, mixC]
    norm_num
  have h1 : E w (mixC 1 (atomComp Z A) (yu, yd, ys, ye)) =
      w.quarkE (((A:ℝ) + Z) / A) ((2 * (A:ℝ) - Z) / A) 0 ((Z:ℝ) / A) := by
    simp only [E, mixC, atomComp]
    norm_num
  have hlo : E w (mixC 0 (atomComp Z A) (yu, yd, ys, ye)) < w.nucE Z A := by
    rw [h0]; exact hbelow Z A hb
  have hhi : w.nucE Z A < E w (mixC 1 (atomComp Z A) (yu, yd, ys, ye)) := by
    rw [h1]; exact hatom Z A hb
  obtain ⟨t, ⟨ht0, ht1⟩, hft⟩ :=
    intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1) hcont.continuousOn ⟨hlo.le, hhi.le⟩
  have ht0' : 0 < t := lt_of_le_of_ne ht0 (by rintro rfl; exact hlo.ne hft)
  have ht1' : t < 1 := lt_of_le_of_ne ht1 (by rintro rfl; exact hhi.ne' hft)
  refine ⟨t, ht0', ht1', neutral_mix hP hq ht0 ht1, ?_, hft⟩
  have hs : 0 < 1 - t := by linarith
  show 0 < t * 0 + (1 - t) * ys
  simp only [mul_zero, zero_add]
  exact mul_pos hs hys

/-- A world with all background axioms but no quark matter below any nucleus. -/
def w0 : World :=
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
  refine ⟨w0, ?_⟩
  rintro ⟨q, _, hq⟩
  obtain ⟨t, _, _, _, _, he⟩ := hq 26 56 w0.fe_bound
  change (940:ℝ) = 930 at he
  norm_num at he
