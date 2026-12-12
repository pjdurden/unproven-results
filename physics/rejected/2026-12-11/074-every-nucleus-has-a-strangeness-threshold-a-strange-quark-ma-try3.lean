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
/-- A composition as a 4-tuple `(yu, yd, ys, ye)`. -/
def NeutralP (p : ℝ × ℝ × ℝ × ℝ) : Prop := Neutral p.1 p.2.1 p.2.2.1 p.2.2.2

/-- Energy per baryon of bulk quark matter at a composition tuple. -/
def Q (w : World) (p : ℝ × ℝ × ℝ × ℝ) : ℝ := w.quarkE p.1 p.2.1 p.2.2.1 p.2.2.2

/-- Flavour content of the neutral atom `(Z, A)`. -/
def atomC (Z A : ℕ) : ℝ × ℝ × ℝ × ℝ :=
  (((A:ℝ) + Z) / A, (2 * (A:ℝ) - Z) / A, 0, (Z:ℝ) / A)

/-- Straight segment in composition space from `x` (t = 0) to `y` (t = 1). -/
def seg (x y : ℝ × ℝ × ℝ × ℝ) (t : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (x.1 + t * (y.1 - x.1), x.2.1 + t * (y.2.1 - x.2.1),
   x.2.2.1 + t * (y.2.2.1 - x.2.2.1), x.2.2.2 + t * (y.2.2.2 - x.2.2.2))

/-- Strangeness threshold: every nucleus is exactly degenerate with some neutral strange
quark-matter composition, and the straight path from the atom's own flavour content to that
composition stays strictly above the nucleus until its endpoint. -/
def Result (w : World) : Prop :=
  ∀ Z A, w.bound Z A → ∃ p : ℝ × ℝ × ℝ × ℝ, NeutralP p ∧ 0 < p.2.2.1 ∧
    Q w p = w.nucE Z A ∧
    ∀ s : ℝ, 0 ≤ s → s < 1 → w.nucE Z A < Q w (seg (atomC Z A) p s)

-- @@ Proof
lemma neutral_seg {x y : ℝ × ℝ × ℝ × ℝ} (hx : NeutralP x) (hy : NeutralP y) (t : ℝ)
    (h0 : 0 ≤ t) (h1 : t ≤ 1) : NeutralP (seg x y t) := by
  obtain ⟨x1, x2, x3, x4, x5, x6⟩ := hx
  obtain ⟨y1, y2, y3, y4, y5, y6⟩ := hy
  have e : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤ u + t * (v - u) := fun u v hu hv => by
    nlinarith [mul_nonneg (sub_nonneg.2 h1) hu, mul_nonneg h0 hv]
  refine ⟨e _ _ x1 y1, e _ _ x2 y2, e _ _ x3 y3, e _ _ x4 y4, ?_, ?_⟩
  · show (x.1 + t * (y.1 - x.1)) + (x.2.1 + t * (y.2.1 - x.2.1))
        + (x.2.2.1 + t * (y.2.2.1 - x.2.2.1)) = 3
    linear_combination (1 - t) * x5 + t * y5
  · show 2 * (x.1 + t * (y.1 - x.1)) - (x.2.1 + t * (y.2.1 - x.2.1))
        - (x.2.2.1 + t * (y.2.2.1 - x.2.2.1)) = 3 * (x.2.2.2 + t * (y.2.2.2 - x.2.2.2))
    linear_combination (1 - t) * x6 + t * y6

lemma seg_seg (a g : ℝ × ℝ × ℝ × ℝ) (t s : ℝ) : seg a (seg a g t) s = seg a g (s * t) := by
  simp only [seg, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring⟩

lemma seg_zero (a g : ℝ × ℝ × ℝ × ℝ) : seg a g 0 = a := by simp [seg]

lemma seg_one (a g : ℝ × ℝ × ℝ × ℝ) : seg a g 1 = g := by simp [seg]

lemma threshold (w : World) (a g : ℝ × ℝ × ℝ × ℝ) (E : ℝ)
    (hE0 : E < Q w a) (hE1 : Q w g < E) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ Q w (seg a g t) = E ∧
      ∀ s : ℝ, 0 ≤ s → s < t → E < Q w (seg a g s) := by
  have hQ : Continuous (Q w) := w.quarkE_cont
  have hs : Continuous (fun t : ℝ => seg a g t) := by
    unfold seg
    fun_prop
  have hcont : Continuous (fun t : ℝ => Q w (seg a g t)) := hQ.comp hs
  have hTc : IsCompact (Set.Icc (0:ℝ) 1 ∩ {t | Q w (seg a g t) ≤ E}) :=
    isCompact_Icc.inter_right (isClosed_le hcont continuous_const)
  have hTne : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 ∩ {t | Q w (seg a g t) ≤ E} :=
    ⟨⟨zero_le_one, le_refl 1⟩, by
      show Q w (seg a g 1) ≤ E
      rw [seg_one]
      exact hE1.le⟩
  obtain ⟨t, htT, hmin⟩ := hTc.exists_isMinOn ⟨1, hTne⟩ continuousOn_id
  rw [isMinOn_iff] at hmin
  obtain ⟨⟨ht0, ht1⟩, htE⟩ := htT
  have htE' : Q w (seg a g t) ≤ E := htE
  have hpos : 0 < t := by
    rcases lt_or_eq_of_le ht0 with h | h
    · exact h
    · rw [← h, seg_zero] at htE'
      linarith
  have hlt : ∀ s : ℝ, 0 ≤ s → s < t → E < Q w (seg a g s) := by
    intro s hs0 hst
    by_contra hc
    push_neg at hc
    have := hmin s ⟨⟨hs0, by linarith⟩, hc⟩
    exact absurd this (not_le.2 hst)
  have heq : Q w (seg a g t) = E := by
    obtain ⟨c, ⟨hc0, hct⟩, hcE⟩ := intermediate_value_Icc' ht0 hcont.continuousOn
      (Set.mem_Icc.2 ⟨htE', by
        show E ≤ Q w (seg a g 0)
        rw [seg_zero]
        exact hE0.le⟩)
    have hcE' : Q w (seg a g c) = E := hcE
    have hcT : c ∈ Set.Icc (0:ℝ) 1 ∩ {t | Q w (seg a g t) ≤ E} :=
      ⟨⟨hc0, by linarith⟩, hcE'.le⟩
    have htc := hmin c hcT
    have hc : c = t := le_antisymm hct htc
    rw [← hc]
    exact hcE'
  exact ⟨t, hpos, ht1, heq, hlt⟩

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hH Z A hb
  obtain ⟨y1, y2, y3, y4, hn, hys, hbelow, -⟩ := metastable w hH
  have hA := w.bound_valid Z A hb
  have ha : NeutralP (atomC Z A) := atom_neutral Z A hA.1 hA.2
  have hg : NeutralP (y1, y2, y3, y4) := hn
  have hE0 : w.nucE Z A < Q w (atomC Z A) := w.atom_stable Z A hb
  have hE1 : Q w (y1, y2, y3, y4) < w.nucE Z A := hbelow Z A hb
  obtain ⟨t, ht0, ht1, heq, hlt⟩ := threshold w _ _ _ hE0 hE1
  refine ⟨seg (atomC Z A) (y1, y2, y3, y4) t, neutral_seg ha hg t ht0.le ht1, ?_, heq, ?_⟩
  · show 0 < 0 + t * (y3 - 0)
    rw [zero_add, sub_zero]
    exact mul_pos ht0 hys
  · intro s hs0 hs1
    rw [seg_seg]
    exact hlt (s * t) (mul_nonneg hs0 ht0.le) (by nlinarith)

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
  refine ⟨flatWorld, fun hR => ?_⟩
  obtain ⟨p, -, -, hp, -⟩ := hR 26 56 flatWorld.fe_bound
  change (940:ℝ) = 930 at hp
  norm_num at hp
