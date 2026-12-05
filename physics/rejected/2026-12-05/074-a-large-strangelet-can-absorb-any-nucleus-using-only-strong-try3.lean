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
/-- Energy per baryon of a lump of composition `(yu, yd, ys, ye)` after it has absorbed, with
strong interactions only (flavour conserved), a neutral atom `(Z, A)` that makes up baryon
fraction `t` of the total. The atom brings no strange quarks. -/
def absorbE (w : World) (yu yd ys ye : ℝ) (Z A : ℕ) (t : ℝ) : ℝ :=
  w.quarkE ((1 - t) * yu + t * (((A:ℝ) + Z) / A)) ((1 - t) * yd + t * ((2 * (A:ℝ) - Z) / A))
    ((1 - t) * ys + t * 0) ((1 - t) * ye + t * ((Z:ℝ) / A))

/-- Strangelet swallowing: there is a neutral strange composition and one dilution threshold
`t0 > 0` such that, for every existing nucleus, absorbing it with strong interactions only
(baryon fraction at most `t0`) gives matter below that nucleus per baryon, but not below the
lump's own energy. -/
def Result (w : World) : Prop :=
  ∃ yu yd ys ye, Neutral yu yd ys ye ∧ 0 < ys ∧ ∃ t0 : ℝ, 0 < t0 ∧
    ∀ Z A, w.bound Z A → ∀ t, 0 ≤ t → t ≤ t0 →
      w.quarkE yu yd ys ye ≤ absorbE w yu yd ys ye Z A t ∧
      absorbE w yu yd ys ye Z A t < w.nucE Z A

-- @@ Proof
lemma Neutral.bounds {a b c d : ℝ} (h : Neutral a b c d) :
    0 ≤ a ∧ a ≤ 3 ∧ 0 ≤ b ∧ b ≤ 3 ∧ 0 ≤ c ∧ c ≤ 3 ∧ 0 ≤ d ∧ d ≤ 3 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1, by linarith, h2, by linarith, h3, by linarith, h4, by linarith⟩

lemma mix_neutral {g1 g2 g3 g4 a b c d t : ℝ} (hg : Neutral g1 g2 g3 g4)
    (ha : Neutral a b c d) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Neutral ((1 - t) * g1 + t * a) ((1 - t) * g2 + t * b) ((1 - t) * g3 + t * c)
      ((1 - t) * g4 + t * d) := by
  obtain ⟨g1n, g2n, g3n, g4n, gs, gq⟩ := hg
  obtain ⟨an, bn, cn, dn, as, aq⟩ := ha
  have hs : 0 ≤ 1 - t := by linarith
  refine ⟨add_nonneg (mul_nonneg hs g1n) (mul_nonneg ht0 an),
    add_nonneg (mul_nonneg hs g2n) (mul_nonneg ht0 bn),
    add_nonneg (mul_nonneg hs g3n) (mul_nonneg ht0 cn),
    add_nonneg (mul_nonneg hs g4n) (mul_nonneg ht0 dn), ?_, ?_⟩
  · linear_combination (1 - t) * gs + t * as
  · linear_combination (1 - t) * gq + t * aq

lemma comp_close {g a t ε : ℝ} (hg0 : 0 ≤ g) (hg3 : g ≤ 3) (ha0 : 0 ≤ a) (ha3 : a ≤ 3)
    (hε : 0 < ε) (ht0 : 0 ≤ t) (ht : t ≤ ε / 6) :
    dist ((1 - t) * g + t * a) g < ε := by
  rw [Real.dist_eq]
  have e : (1 - t) * g + t * a - g = t * (a - g) := by ring
  rw [e, abs_mul, abs_of_nonneg ht0]
  have h1 : |a - g| ≤ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h2 := mul_le_mul_of_nonneg_left h1 ht0
  linarith

lemma mix_dist {g1 g2 g3 g4 a b c d t ε : ℝ} (hg : Neutral g1 g2 g3 g4)
    (ha : Neutral a b c d) (hε : 0 < ε) (ht0 : 0 ≤ t) (ht : t ≤ ε / 6) :
    dist (((1 - t) * g1 + t * a, (1 - t) * g2 + t * b, (1 - t) * g3 + t * c,
      (1 - t) * g4 + t * d) : ℝ × ℝ × ℝ × ℝ) (g1, g2, g3, g4) < ε := by
  obtain ⟨p1, q1, p2, q2, p3, q3, p4, q4⟩ := hg.bounds
  obtain ⟨r1, s1, r2, s2, r3, s3, r4, s4⟩ := ha.bounds
  simp only [Prod.dist_eq]
  exact max_lt (comp_close p1 q1 r1 s1 hε ht0 ht)
    (max_lt (comp_close p2 q2 r2 s2 hε ht0 ht)
      (max_lt (comp_close p3 q3 r3 s3 hε ht0 ht) (comp_close p4 q4 r4 s4 hε ht0 ht)))

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  obtain ⟨yu, yd, ys, ye, hn, hmin, hlt⟩ := h
  have hys : 0 < ys := by
    by_contra hc
    have h0 : ys = 0 := le_antisymm (not_lt.mp hc) hn.2.2.1
    subst h0
    exact absurd hlt (not_lt.mpr (w.ud_unstable _ _ _ hn).le)
  have hopen : IsOpen {p : ℝ × ℝ × ℝ × ℝ |
      w.quarkE p.1 p.2.1 p.2.2.1 p.2.2.2 < w.nucE 26 56} :=
    isOpen_lt w.quarkE_cont continuous_const
  have hmem : ((yu, yd, ys, ye) : ℝ × ℝ × ℝ × ℝ) ∈ {p : ℝ × ℝ × ℝ × ℝ |
      w.quarkE p.1 p.2.1 p.2.2.1 p.2.2.2 < w.nucE 26 56} := by
    simp only [Set.mem_setOf_eq]
    exact hlt
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen _ hmem
  refine ⟨yu, yd, ys, ye, hn, hys, min (ε / 6) 1, lt_min (by positivity) one_pos, ?_⟩
  intro Z A hb t ht0 ht
  obtain ⟨hA, hZ⟩ := w.bound_valid Z A hb
  have hat := atom_neutral Z A hA hZ
  have ht6 : t ≤ ε / 6 := le_trans ht (min_le_left _ _)
  have ht1 : t ≤ 1 := le_trans ht (min_le_right _ _)
  have hmixN := mix_neutral hn hat ht0 ht1
  have hd := mix_dist hn hat hε ht0 ht6
  have hin := hball (Metric.mem_ball.mpr hd)
  simp only [Set.mem_setOf_eq] at hin
  refine ⟨hmin _ _ _ _ hmixN, ?_⟩
  exact lt_of_lt_of_le hin (w.fe_min Z A hb)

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
  refine ⟨flatWorld, ?_⟩
  rintro ⟨_, _, _, _, _, _, t0, ht0, hall⟩
  have h := (hall 26 56 flatWorld.fe_bound 0 le_rfl ht0.le).2
  change (940:ℝ) < 930 at h
  norm_num at h
