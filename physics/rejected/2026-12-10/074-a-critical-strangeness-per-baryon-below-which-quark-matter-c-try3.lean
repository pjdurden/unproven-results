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
/-- Critical strangeness: below `sc` strange quarks per baryon, all neutral quark matter is
above ⁵⁶Fe; at exactly `sc` some neutral matter is degenerate with ⁵⁶Fe; and every neutral
quark matter below ⁵⁶Fe carries strictly more than `sc` strange quarks per baryon. -/
def Result (w : World) : Prop :=
  ∃ sc : ℝ, 0 < sc ∧ sc < 2 ∧
    (∃ yu yd ye, Neutral yu yd sc ye ∧ w.quarkE yu yd sc ye = w.nucE 26 56) ∧
    (∀ yu yd ys ye, Neutral yu yd ys ye → ys < sc → w.nucE 26 56 < w.quarkE yu yd ys ye) ∧
    (∀ yu yd ys ye, Neutral yu yd ys ye → w.quarkE yu yd ys ye < w.nucE 26 56 → sc < ys)

-- @@ Proof
lemma below_shift (w : World) {a b c d : ℝ} (hn : Neutral a b c d)
    (hlt : w.quarkE a b c d < w.nucE 26 56) :
    ∃ a' b' c' d', Neutral a' b' c' d' ∧ w.quarkE a' b' c' d' < w.nucE 26 56 ∧ c' < c := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hn
  have hc : 0 < c := by
    rcases lt_or_eq_of_le h3 with h | h
    · exact h
    · exfalso
      subst h
      exact absurd hlt (not_lt.mpr (w.ud_unstable a b d ⟨h1, h2, le_refl _, h4, h5, h6⟩).le)
  have hcont : Continuous (fun t : ℝ =>
      w.quarkE ((1-t)*a + t) ((1-t)*b + 2*t) ((1-t)*c) ((1-t)*d)) := by
    have hg : Continuous (fun t : ℝ =>
        ((1-t)*a + t, (1-t)*b + 2*t, (1-t)*c, (1-t)*d)) := by fun_prop
    exact w.quarkE_cont.comp hg
  have hopen : IsOpen {t : ℝ |
      w.quarkE ((1-t)*a + t) ((1-t)*b + 2*t) ((1-t)*c) ((1-t)*d) < w.nucE 26 56} :=
    isOpen_lt hcont continuous_const
  have h0 : (0:ℝ) ∈ {t : ℝ |
      w.quarkE ((1-t)*a + t) ((1-t)*b + 2*t) ((1-t)*c) ((1-t)*d) < w.nucE 26 56} := by
    simp only [Set.mem_setOf_eq, sub_zero, one_mul, add_zero, mul_zero]
    exact hlt
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds h0)
  have ht0 : 0 < min (ε/2) (1/2:ℝ) := lt_min (by linarith) (by norm_num)
  have ht1 : min (ε/2) (1/2:ℝ) ≤ 1/2 := min_le_right _ _
  have htε : min (ε/2) (1/2:ℝ) < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have htb : min (ε/2) (1/2:ℝ) ∈ Metric.ball (0:ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht0]
    exact htε
  have hq := hball htb
  have h1t : 0 ≤ 1 - min (ε/2) (1/2:ℝ) := by linarith
  refine ⟨(1 - min (ε/2) (1/2:ℝ))*a + min (ε/2) (1/2:ℝ),
    (1 - min (ε/2) (1/2:ℝ))*b + 2*min (ε/2) (1/2:ℝ),
    (1 - min (ε/2) (1/2:ℝ))*c, (1 - min (ε/2) (1/2:ℝ))*d,
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hq, ?_⟩
  · exact add_nonneg (mul_nonneg h1t h1) ht0.le
  · exact add_nonneg (mul_nonneg h1t h2) (by linarith)
  · exact mul_nonneg h1t h3
  · exact mul_nonneg h1t h4
  · linear_combination (1 - min (ε/2) (1/2:ℝ)) * h5
  · linear_combination (1 - min (ε/2) (1/2:ℝ)) * h6
  · have := mul_pos ht0 hc
    nlinarith

def lowSet (w : World) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {p | Neutral p.1 p.2.1 p.2.2.1 p.2.2.2 ∧
    w.quarkE p.1 p.2.1 p.2.2.1 p.2.2.2 ≤ w.nucE 26 56}

lemma mem_lowSet {w : World} {a b c d : ℝ} (hn : Neutral a b c d)
    (hle : w.quarkE a b c d ≤ w.nucE 26 56) : (a, b, c, d) ∈ lowSet w := by
  simp only [lowSet, Set.mem_setOf_eq]
  exact ⟨hn, hle⟩

lemma lowSet_closed (w : World) : IsClosed (lowSet w) := by
  simp only [lowSet, Neutral, Set.setOf_and]
  repeat' apply IsClosed.inter
  all_goals first
    | exact isClosed_le w.quarkE_cont continuous_const
    | exact isClosed_le (by fun_prop) (by fun_prop)
    | exact isClosed_eq (by fun_prop) (by fun_prop)

lemma lowSet_compact (w : World) : IsCompact (lowSet w) := by
  have hbox : IsCompact (Set.Icc (0:ℝ) 3 ×ˢ (Set.Icc (0:ℝ) 3 ×ˢ
      (Set.Icc (0:ℝ) 3 ×ˢ Set.Icc (0:ℝ) 3))) :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  refine hbox.of_isClosed_subset (lowSet_closed w) ?_
  rintro ⟨a, b, c, d⟩ hp
  have hp' : Neutral a b c d ∧ w.quarkE a b c d ≤ w.nucE 26 56 := hp
  obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, _⟩ := hp'
  refine Set.mk_mem_prod (Set.mem_Icc.mpr ⟨h1, ?_⟩)
    (Set.mk_mem_prod (Set.mem_Icc.mpr ⟨h2, ?_⟩)
      (Set.mk_mem_prod (Set.mem_Icc.mpr ⟨h3, ?_⟩) (Set.mem_Icc.mpr ⟨h4, ?_⟩)))
  all_goals linarith

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  obtain ⟨g1, g2, g3, g4, hg, _, hglt⟩ := h
  have hne : (lowSet w).Nonempty := ⟨(g1, g2, g3, g4), mem_lowSet hg hglt.le⟩
  have hco : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ => p.2.2.1) (lowSet w) :=
    (by fun_prop : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => p.2.2.1)).continuousOn
  obtain ⟨⟨m1, m2, m3, m4⟩, hmS, hmin⟩ := (lowSet_compact w).exists_isMinOn hne hco
  have hm : Neutral m1 m2 m3 m4 ∧ w.quarkE m1 m2 m3 m4 ≤ w.nucE 26 56 := hmS
  obtain ⟨hmn, hmle⟩ := hm
  have hlow : ∀ a b c d, Neutral a b c d → w.quarkE a b c d ≤ w.nucE 26 56 → m3 ≤ c :=
    fun a b c d hn hle => isMinOn_iff.mp hmin (a, b, c, d) (mem_lowSet hn hle)
  have hbelow : ∀ a b c d, Neutral a b c d → w.quarkE a b c d < w.nucE 26 56 → m3 < c := by
    intro a b c d hn hlt
    obtain ⟨a', b', c', d', hn', hlt', hc'⟩ := below_shift w hn hlt
    exact lt_of_le_of_lt (hlow a' b' c' d' hn' hlt'.le) hc'
  refine ⟨m3, ?_, ?_, ⟨m1, m2, m4, hmn, ?_⟩, ?_, hbelow⟩
  · by_contra hneg
    have h0 : m3 = 0 := le_antisymm (not_lt.mp hneg) hmn.2.2.1
    subst h0
    exact absurd hmle (not_le.mpr (w.ud_unstable m1 m2 m4 hmn))
  · obtain ⟨a', b', c', d', hn', hlt', hc'⟩ := below_shift w hg hglt
    have h1 := hlow a' b' c' d' hn' hlt'.le
    have h2 := hg.ys_le_two
    linarith
  · refine le_antisymm hmle ?_
    by_contra hneg
    exact lt_irrefl _ (hbelow m1 m2 m3 m4 hmn (not_le.mp hneg))
  · intro a b c d hn hc
    by_contra hneg
    have := hlow a b c d hn (not_lt.mp hneg)
    linarith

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
  rintro ⟨sc, _, _, ⟨_, _, _, _, he⟩, _, _⟩
  change (940:ℝ) = 930 at he
  norm_num at he
