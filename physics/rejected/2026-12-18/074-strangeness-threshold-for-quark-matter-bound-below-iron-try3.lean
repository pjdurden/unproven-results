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
/-- Sharp strangeness threshold `s > 0` relative to ⁵⁶Fe: neutral quark matter with
strangeness below `s` lies above iron, some neutral composition with strangeness exactly `s`
is energy-degenerate with iron, and every ground-state composition has strangeness
strictly above `s`. -/
def Result (w : World) : Prop :=
  ∃ s : ℝ, 0 < s ∧
    (∀ yu yd ys ye, Neutral yu yd ys ye → ys < s → w.nucE 26 56 < w.quarkE yu yd ys ye) ∧
    (∃ yu yd ye, Neutral yu yd s ye ∧ w.quarkE yu yd s ye = w.nucE 26 56) ∧
    (∀ yu yd ys ye, Neutral yu yd ys ye →
      (∀ a b c d, Neutral a b c d → w.quarkE yu yd ys ye ≤ w.quarkE a b c d) → s < ys)

-- @@ Proof
/-- Neutral compositions bound at or below iron. -/
def KFe (w : World) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {p | Neutral p.1 p.2.1 p.2.2.1 p.2.2.2 ∧ w.quarkE p.1 p.2.1 p.2.2.1 p.2.2.2 ≤ w.nucE 26 56}

lemma mem_KFe (w : World) (q : ℝ × ℝ × ℝ × ℝ) :
    q ∈ KFe w ↔ (Neutral q.1 q.2.1 q.2.2.1 q.2.2.2 ∧
      w.quarkE q.1 q.2.1 q.2.2.1 q.2.2.2 ≤ w.nucE 26 56) := Iff.rfl

lemma KFe_closed (w : World) : IsClosed (KFe w) := by
  have h1 : IsClosed {p : ℝ × ℝ × ℝ × ℝ | Neutral p.1 p.2.1 p.2.2.1 p.2.2.2} := by
    simp only [Neutral, Set.setOf_and]
    repeat' apply IsClosed.inter
    all_goals first
      | exact isClosed_le (by fun_prop) (by fun_prop)
      | exact isClosed_eq (by fun_prop) (by fun_prop)
  unfold KFe
  rw [Set.setOf_and]
  exact h1.inter (isClosed_le w.quarkE_cont continuous_const)

lemma KFe_compact (w : World) : IsCompact (KFe w) := by
  have hI : IsCompact (Set.Icc (0:ℝ) 3 ×ˢ (Set.Icc (0:ℝ) 3 ×ˢ
      (Set.Icc (0:ℝ) 3 ×ˢ Set.Icc (0:ℝ) 3))) :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  refine hI.of_isClosed_subset (KFe_closed w) ?_
  intro q hq
  obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, _⟩ := (mem_KFe w q).mp hq
  simp only [Set.mem_prod, Set.mem_Icc]
  exact ⟨⟨h1, by linarith⟩, ⟨h2, by linarith⟩, ⟨h3, by linarith⟩, h4, by linarith⟩

/-- Mixing in a little neutral ud matter lowers strangeness while keeping the energy
below any strict bound. -/
lemma push_down (w : World) {E yu yd ys ye : ℝ} (hn : Neutral yu yd ys ye) (hys : 0 < ys)
    (hlt : w.quarkE yu yd ys ye < E) :
    ∃ a b c d, Neutral a b c d ∧ c < ys ∧ w.quarkE a b c d < E := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hn
  have hc : Continuous (fun t : ℝ => w.quarkE ((1 - t) * yu + t * 1) ((1 - t) * yd + t * 2)
      ((1 - t) * ys) ((1 - t) * ye)) := by
    have := w.quarkE_cont.comp (f := fun t : ℝ =>
      ((1 - t) * yu + t * 1, (1 - t) * yd + t * 2, (1 - t) * ys, (1 - t) * ye)) (by fun_prop)
    exact this
  have h0 : w.quarkE ((1 - 0) * yu + 0 * 1) ((1 - 0) * yd + 0 * 2) ((1 - 0) * ys)
      ((1 - 0) * ye) < E := by
    simpa using hlt
  have hev := (hc.tendsto 0).eventually (gt_mem_nhds h0)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  obtain ⟨t, ht0, ht1, htε⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 / 2 ∧ t < ε :=
    ⟨min (ε / 2) (1 / 2), lt_min (by linarith) (by norm_num), min_le_right _ _,
      lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩
  have hd : dist t 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht0]
    exact htε
  have hq := hball hd
  refine ⟨(1 - t) * yu + t * 1, (1 - t) * yd + t * 2, (1 - t) * ys, (1 - t) * ye,
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, hq⟩
  · exact add_nonneg (mul_nonneg (by linarith) h1) (by linarith)
  · exact add_nonneg (mul_nonneg (by linarith) h2) (by linarith)
  · exact mul_nonneg (by linarith) h3
  · exact mul_nonneg (by linarith) h4
  · linear_combination (1 - t) * h5
  · linear_combination (1 - t) * h6
  · nlinarith [mul_pos ht0 hys]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  obtain ⟨gu, gd, gs, ge, hgn, _, hglt⟩ := h
  have hne : (KFe w).Nonempty := ⟨(gu, gd, gs, ge), (mem_KFe w _).mpr ⟨hgn, hglt.le⟩⟩
  obtain ⟨⟨pu, pd, ps, pe⟩, hpK, hpmin⟩ := (KFe_compact w).exists_isMinOn hne
    (f := fun q : ℝ × ℝ × ℝ × ℝ => q.2.2.1) (Continuous.continuousOn (by fun_prop))
  obtain ⟨hpN, hpE⟩ := (mem_KFe w _).mp hpK
  change Neutral pu pd ps pe at hpN
  change w.quarkE pu pd ps pe ≤ w.nucE 26 56 at hpE
  have hmin : ∀ q ∈ KFe w, ps ≤ q.2.2.1 := fun q hq => isMinOn_iff.mp hpmin q hq
  have hbelow : ∀ yu yd ys ye, Neutral yu yd ys ye → ys < ps →
      w.nucE 26 56 < w.quarkE yu yd ys ye := by
    intro yu yd ys ye hn hlt
    by_contra hc
    have hle : ps ≤ ys := hmin (yu, yd, ys, ye) ((mem_KFe w _).mpr ⟨hn, not_lt.mp hc⟩)
    linarith
  have hspos : 0 < ps := by
    rcases eq_or_lt_of_le hpN.2.2.1 with h | h
    · subst h
      have := w.ud_unstable _ _ _ hpN
      linarith
    · exact h
  have hdeg : w.quarkE pu pd ps pe = w.nucE 26 56 := by
    rcases eq_or_lt_of_le hpE with h | h
    · exact h
    · exfalso
      obtain ⟨a, b, c, d, hn, hc, hq⟩ := push_down w hpN hspos h
      have := hbelow a b c d hn hc
      linarith
  refine ⟨ps, hspos, hbelow, ⟨pu, pd, pe, hpN, hdeg⟩, ?_⟩
  intro yu yd ys ye hn hgs
  have hE : w.quarkE yu yd ys ye < w.nucE 26 56 :=
    lt_of_le_of_lt (hgs gu gd gs ge hgn) hglt
  have hge : ps ≤ ys := by
    by_contra hc
    have := hbelow yu yd ys ye hn (not_le.mp hc)
    linarith
  rcases eq_or_lt_of_le hge with h | h
  · exfalso
    have hys0 : 0 < ys := lt_of_lt_of_le hspos hge
    obtain ⟨a, b, c, d, hn', hc, hq⟩ := push_down w hn hys0 hE
    have := hbelow a b c d hn' (by linarith)
    linarith
  · exact h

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
  rintro ⟨s, _, _, ⟨yu, yd, ye, _, h⟩, _⟩
  change (940:ℝ) = 930 at h
  norm_num at h
