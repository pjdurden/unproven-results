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
/-- There is a strangeness threshold `s > 0` with two properties. Every neutral bulk quark
composition at or below the ⁵⁶Fe energy has at least `s` strange quarks per baryon. Every
bound nucleus has a neutral strange quark composition of exactly the same energy per baryon. -/
def Result (w : World) : Prop :=
  ∃ s : ℝ, 0 < s ∧
    (∀ yu yd ys ye, Neutral yu yd ys ye → w.quarkE yu yd ys ye ≤ w.nucE 26 56 → s ≤ ys) ∧
    (∀ Z A, w.bound Z A → ∃ yu yd ys ye, Neutral yu yd ys ye ∧ 0 < ys ∧
      w.quarkE yu yd ys ye = w.nucE Z A)

-- @@ Proof
def strangeSet (w : World) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {p | 0 ≤ p.1} ∩ {p | 0 ≤ p.2.1} ∩ {p | 0 ≤ p.2.2.1} ∩ {p | 0 ≤ p.2.2.2} ∩
    {p | p.1 + p.2.1 + p.2.2.1 = 3} ∩ {p | 2 * p.1 - p.2.1 - p.2.2.1 = 3 * p.2.2.2} ∩
    {p | w.quarkE p.1 p.2.1 p.2.2.1 p.2.2.2 ≤ w.nucE 26 56}

lemma mem_strangeSet {w : World} {a b c d : ℝ} :
    (a, b, c, d) ∈ strangeSet w ↔ Neutral a b c d ∧ w.quarkE a b c d ≤ w.nucE 26 56 := by
  simp only [strangeSet, Set.mem_inter_iff, Set.mem_setOf_eq, Neutral]
  tauto

lemma strangeSet_closed (w : World) : IsClosed (strangeSet w) := by
  unfold strangeSet
  refine IsClosed.inter ?_ (isClosed_le w.quarkE_cont continuous_const)
  repeat' apply IsClosed.inter
  all_goals first
    | exact isClosed_le (by fun_prop) (by fun_prop)
    | exact isClosed_eq (by fun_prop) (by fun_prop)

lemma strangeSet_compact (w : World) : IsCompact (strangeSet w) := by
  have hI : IsCompact (Set.Icc (0:ℝ) 3) := isCompact_Icc
  refine (hI.prod (hI.prod (hI.prod hI))).of_isClosed_subset (strangeSet_closed w) ?_
  rintro ⟨a, b, c, d⟩ hp
  obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, -⟩ := mem_strangeSet.1 hp
  exact Set.mk_mem_prod ⟨h1, by linarith⟩ (Set.mk_mem_prod ⟨h2, by linarith⟩
    (Set.mk_mem_prod ⟨h3, by linarith⟩ ⟨h4, by linarith⟩))

lemma floor (w : World) (h : Hypothesis w) : ∃ s : ℝ, 0 < s ∧
    ∀ a b c d, Neutral a b c d → w.quarkE a b c d ≤ w.nucE 26 56 → s ≤ c := by
  obtain ⟨g1, g2, g3, g4, hn, -, hlt⟩ := h
  have hne : (strangeSet w).Nonempty := ⟨(g1, g2, g3, g4), mem_strangeSet.2 ⟨hn, hlt.le⟩⟩
  obtain ⟨p, hp, hmin⟩ := (strangeSet_compact w).exists_isMinOn hne
    (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ × ℝ => p.2.2.1).continuousOn
  obtain ⟨a, b, c, d⟩ := p
  obtain ⟨hpn, hpE⟩ := mem_strangeSet.1 hp
  refine ⟨c, ?_, ?_⟩
  · rcases hpn.2.2.1.lt_or_eq with hc | hc
    · exact hc
    · subst hc
      have := w.ud_unstable a b d hpn
      linarith
  · intro a' b' c' d' hn' hE'
    exact isMinOn_iff.1 hmin (a', b', c', d') (mem_strangeSet.2 ⟨hn', hE'⟩)

lemma seg_neutral {a b c d a' b' c' d' τ : ℝ} (h : Neutral a b c d) (h' : Neutral a' b' c' d')
    (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    Neutral ((1 - τ) * a + τ * a') ((1 - τ) * b + τ * b') ((1 - τ) * c + τ * c')
      ((1 - τ) * d + τ * d') := by
  obtain ⟨ha, hb, hc, hd, h5, h6⟩ := h
  obtain ⟨ha', hb', hc', hd', h5', h6'⟩ := h'
  have ht : 0 ≤ 1 - τ := by linarith
  exact ⟨add_nonneg (mul_nonneg ht ha) (mul_nonneg h0 ha'),
    add_nonneg (mul_nonneg ht hb) (mul_nonneg h0 hb'),
    add_nonneg (mul_nonneg ht hc) (mul_nonneg h0 hc'),
    add_nonneg (mul_nonneg ht hd) (mul_nonneg h0 hd'),
    by linear_combination (1 - τ) * h5 + τ * h5',
    by linear_combination (1 - τ) * h6 + τ * h6'⟩

lemma seg_cont (w : World) (a b c d a' b' c' d' : ℝ) :
    Continuous (fun τ : ℝ => w.quarkE ((1 - τ) * a + τ * a') ((1 - τ) * b + τ * b')
      ((1 - τ) * c + τ * c') ((1 - τ) * d + τ * d')) := by
  have hγ : Continuous (fun τ : ℝ => ((1 - τ) * a + τ * a', (1 - τ) * b + τ * b',
      (1 - τ) * c + τ * c', (1 - τ) * d + τ * d')) := by fun_prop
  exact w.quarkE_cont.comp hγ

lemma seg_ivt (w : World) {a b c d a' b' c' d' E : ℝ} (h0 : E < w.quarkE a b c d)
    (h1 : w.quarkE a' b' c' d' < E) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ w.quarkE ((1 - τ) * a + τ * a') ((1 - τ) * b + τ * b')
      ((1 - τ) * c + τ * c') ((1 - τ) * d + τ * d') = E := by
  have hmem := intermediate_value_Icc' (zero_le_one : (0:ℝ) ≤ 1)
    (seg_cont w a b c d a' b' c' d').continuousOn
  have e0 : w.quarkE ((1 - 0) * a + 0 * a') ((1 - 0) * b + 0 * b') ((1 - 0) * c + 0 * c')
      ((1 - 0) * d + 0 * d') = w.quarkE a b c d := by norm_num
  have e1 : w.quarkE ((1 - 1) * a + 1 * a') ((1 - 1) * b + 1 * b') ((1 - 1) * c + 1 * c')
      ((1 - 1) * d + 1 * d') = w.quarkE a' b' c' d' := by norm_num
  obtain ⟨τ, ⟨hτ0, hτ1⟩, hτ⟩ :=
    hmem (Set.mem_Icc.2 ⟨(e1.trans_lt h1).le, (h0.trans_eq e0.symm).le⟩)
  rcases hτ0.lt_or_eq with hpos | hz
  · exact ⟨τ, hpos, hτ1, hτ⟩
  · subst hz
    have : w.quarkE a b c d = E := e0.symm.trans hτ
    linarith

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  obtain ⟨s, hs, hfl⟩ := floor w h
  refine ⟨s, hs, hfl, ?_⟩
  intro Z A hb
  obtain ⟨g1, g2, g3, g4, hg, hg3, hgb, -⟩ := metastable w h
  have hA := w.bound_valid Z A hb
  have hat := atom_neutral Z A hA.1 hA.2
  obtain ⟨τ, hτ0, hτ1, hτ⟩ := seg_ivt w (w.atom_stable Z A hb) (hgb Z A hb)
  refine ⟨_, _, _, _, seg_neutral hat hg hτ0.le hτ1, ?_, hτ⟩
  have := mul_pos hτ0 hg3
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
  rintro ⟨s, -, -, htw⟩
  obtain ⟨_, _, _, _, -, -, heq⟩ := htw 26 56 ⟨by norm_num, by norm_num⟩
  change (940:ℝ) = 930 at heq
  norm_num at heq
