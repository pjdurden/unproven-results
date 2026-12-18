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
/-- `p = (yu, yd, ys, ye)` is an `η`-approximate ground state of neutral bulk quark matter:
it is neutral and its energy per baryon is within `η` of every neutral composition. -/
def NearGround (w : World) (η yu yd ys ye : ℝ) : Prop :=
  Neutral yu yd ys ye ∧
    ∀ a b c d, Neutral a b c d → w.quarkE yu yd ys ye ≤ w.quarkE a b c d + η

/-- A ground state exists, and there is a uniform margin `η > 0` such that every
`η`-approximate ground state has strangeness at least `η` per baryon and lies at least `η`
below every bound nucleus. -/
def Result (w : World) : Prop :=
  ∃ η : ℝ, 0 < η ∧
    (∃ yu yd ys ye, NearGround w 0 yu yd ys ye) ∧
    ∀ yu yd ys ye, NearGround w η yu yd ys ye →
      η ≤ ys ∧ ∀ Z A, w.bound Z A → w.quarkE yu yd ys ye + η < w.nucE Z A

-- @@ Proof
/-- Neutral compositions with quark-matter energy at most `c`. -/
def lowSet (w : World) (c : ℝ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {p | 0 ≤ p.1} ∩ {p | 0 ≤ p.2.1} ∩ {p | 0 ≤ p.2.2.1} ∩ {p | 0 ≤ p.2.2.2} ∩
    {p | p.1 + p.2.1 + p.2.2.1 = 3} ∩ {p | 2 * p.1 - p.2.1 - p.2.2.1 = 3 * p.2.2.2} ∩
    {p | w.quarkE p.1 p.2.1 p.2.2.1 p.2.2.2 ≤ c}

lemma mem_lowSet {w : World} {c yu yd ys ye : ℝ} (hN : Neutral yu yd ys ye)
    (hle : w.quarkE yu yd ys ye ≤ c) :
    ((yu, yd, ys, ye) : ℝ × ℝ × ℝ × ℝ) ∈ lowSet w c := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hN
  exact Set.mem_inter (Set.mem_inter (Set.mem_inter (Set.mem_inter (Set.mem_inter
    (Set.mem_inter h1 h2) h3) h4) h5) h6) hle

lemma lowSet_closed (w : World) (c : ℝ) : IsClosed (lowSet w c) := by
  have h1 : IsClosed {p : ℝ × ℝ × ℝ × ℝ | 0 ≤ p.1} := isClosed_le continuous_const (by fun_prop)
  have h2 : IsClosed {p : ℝ × ℝ × ℝ × ℝ | 0 ≤ p.2.1} :=
    isClosed_le continuous_const (by fun_prop)
  have h3 : IsClosed {p : ℝ × ℝ × ℝ × ℝ | 0 ≤ p.2.2.1} :=
    isClosed_le continuous_const (by fun_prop)
  have h4 : IsClosed {p : ℝ × ℝ × ℝ × ℝ | 0 ≤ p.2.2.2} :=
    isClosed_le continuous_const (by fun_prop)
  have h5 : IsClosed {p : ℝ × ℝ × ℝ × ℝ | p.1 + p.2.1 + p.2.2.1 = 3} :=
    isClosed_eq (by fun_prop) continuous_const
  have h6 : IsClosed {p : ℝ × ℝ × ℝ × ℝ | 2 * p.1 - p.2.1 - p.2.2.1 = 3 * p.2.2.2} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  have h7 : IsClosed {p : ℝ × ℝ × ℝ × ℝ | w.quarkE p.1 p.2.1 p.2.2.1 p.2.2.2 ≤ c} :=
    isClosed_le w.quarkE_cont continuous_const
  exact ((((((h1.inter h2).inter h3).inter h4).inter h5).inter h6).inter h7)

lemma lowSet_compact (w : World) (c : ℝ) : IsCompact (lowSet w c) := by
  have hB : IsCompact (Set.Icc (0:ℝ) 3 ×ˢ Set.Icc (0:ℝ) 3 ×ˢ Set.Icc (0:ℝ) 3 ×ˢ
      Set.Icc (0:ℝ) 3) :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  refine hB.of_isClosed_subset (lowSet_closed w c) ?_
  intro p hp
  simp only [lowSet, Set.mem_inter_iff, Set.mem_setOf_eq] at hp
  obtain ⟨⟨⟨⟨⟨⟨q1, q2⟩, q3⟩, q4⟩, q5⟩, q6⟩, _⟩ := hp
  simp only [Set.mem_prod, Set.mem_Icc]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

/-- Below any level `c` under iron, neutral quark matter needs strangeness at least `δ > 0`. -/
lemma strangeness_gap (w : World) (c : ℝ) (hc : c < w.nucE 26 56) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ yu yd ys ye, Neutral yu yd ys ye → ys < δ →
      c < w.quarkE yu yd ys ye := by
  rcases (lowSet w c).eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun yu yd ys ye hN _ => ?_⟩
    by_contra hcon
    push_neg at hcon
    have hm := mem_lowSet hN hcon
    rw [he] at hm
    exact hm
  · obtain ⟨q, hq, hmin⟩ := (lowSet_compact w c).exists_isMinOn hne
      (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ × ℝ => p.2.2.1).continuousOn
    have hq' := hq
    simp only [lowSet, Set.mem_inter_iff, Set.mem_setOf_eq] at hq'
    obtain ⟨⟨⟨⟨⟨⟨q1, q2⟩, q3⟩, q4⟩, q5⟩, q6⟩, q7⟩ := hq'
    have hN : Neutral q.1 q.2.1 q.2.2.1 q.2.2.2 := ⟨q1, q2, q3, q4, q5, q6⟩
    have hpos : 0 < q.2.2.1 := by
      by_contra hcon
      have hz : q.2.2.1 = 0 := le_antisymm (not_lt.mp hcon) q3
      have hN0 : Neutral q.1 q.2.1 0 q.2.2.2 := by rw [← hz]; exact hN
      have hu := w.ud_unstable q.1 q.2.1 q.2.2.2 hN0
      rw [hz] at q7
      linarith
    refine ⟨q.2.2.1, hpos, fun yu yd ys ye hN' hys => ?_⟩
    by_contra hcon
    push_neg at hcon
    have hm := mem_lowSet hN' hcon
    have hle : q.2.2.1 ≤ ys := isMinOn_iff.mp hmin _ hm
    linarith

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨gu, gd, gs, ge, hn, hmin, hlt⟩
  obtain ⟨δ, hδ, hgap⟩ :=
    strangeness_gap w ((w.quarkE gu gd gs ge + w.nucE 26 56) / 2) (by linarith)
  refine ⟨min δ ((w.nucE 26 56 - w.quarkE gu gd gs ge) / 4), lt_min hδ (by linarith),
    ⟨gu, gd, gs, ge, hn, fun a b c d h => by rw [add_zero]; exact hmin a b c d h⟩, ?_⟩
  rintro yu yd ys ye ⟨hN, hnear⟩
  have hη1 : min δ ((w.nucE 26 56 - w.quarkE gu gd gs ge) / 4) ≤ δ := min_le_left _ _
  have hη2 : min δ ((w.nucE 26 56 - w.quarkE gu gd gs ge) / 4) ≤
      (w.nucE 26 56 - w.quarkE gu gd gs ge) / 4 := min_le_right _ _
  have hup := hnear gu gd gs ge hn
  refine ⟨?_, fun Z A hb => ?_⟩
  · by_contra hc
    push_neg at hc
    have := hgap yu yd ys ye hN (lt_of_lt_of_le hc hη1)
    linarith
  · have := w.fe_min Z A hb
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
  rintro ⟨η, hη, _, hall⟩
  have hN : Neutral 1 2 0 0 :=
    ⟨by norm_num, by norm_num, le_refl _, le_refl _, by norm_num, by norm_num⟩
  have h := (hall 1 2 0 0 ⟨hN, fun a b c d _ => by
    show (940:ℝ) ≤ 940 + η
    linarith⟩).1
  linarith

theorem reverse (w : World) (h : Result w) : Hypothesis w := by
  obtain ⟨η, hη, ⟨gu, gd, gs, ge, hn, hmin⟩, hall⟩ := h
  have hng : NearGround w η gu gd gs ge :=
    ⟨hn, fun a b c d h => by have := hmin a b c d h; linarith⟩
  obtain ⟨_, hbelow⟩ := hall gu gd gs ge hng
  refine ⟨gu, gd, gs, ge, hn, fun a b c d h => by have := hmin a b c d h; linarith, ?_⟩
  have := hbelow 26 56 w.fe_bound
  linarith
