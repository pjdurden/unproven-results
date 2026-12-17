-- @@ Hyp
/-- Physical space; units with c = 1. -/
abbrev Space3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The electron/positron content of a universe in Minkowski spacetime, in a fixed inertial
frame. Particles are maximal pieces of world line between creation and annihilation, as an
ordinary observer would count them. They are labelled by natural numbers.
No relation between different particles (common mass, common charge magnitude, pairing at
vertices) is assumed. -/
structure World : Type where
  /-- labels of the particles that exist -/
  particles : Set ℕ
  nonempty : particles.Nonempty
  /-- electric charge: negative for electrons, positive for positrons -/
  charge : ℕ → ℝ
  charge_ne : ∀ p ∈ particles, charge p ≠ 0
  mass : ℕ → ℝ
  mass_pos : ∀ p ∈ particles, 0 < mass p
  /-- coordinate time of creation (`⊥` if it always existed) -/
  birth : ℕ → EReal
  /-- coordinate time of annihilation (`⊤` if it exists forever) -/
  death : ℕ → EReal
  birth_lt_death : ∀ p ∈ particles, birth p < death p
  /-- position at each time; meaningful between birth and death, endpoints included -/
  pos : ℕ → ℝ → Space3
  /-- trajectories are timelike (kinks from scattering are allowed) -/
  subluminal : ∀ p ∈ particles, ∀ s t : ℝ, s ≠ t →
    birth p ≤ (s : EReal) → (s : EReal) ≤ death p →
    birth p ≤ (t : EReal) → (t : EReal) ≤ death p →
    ‖pos p s - pos p t‖ < |s - t|
  /-- only finitely many particles visit any bounded region of spacetime -/
  locally_finite : ∀ R : ℝ,
    {p : ℕ | p ∈ particles ∧ ∃ t : ℝ, |t| ≤ R ∧ birth p ≤ (t : EReal) ∧
      (t : EReal) ≤ death p ∧ ‖pos p t‖ ≤ R}.Finite

/-- `p` and `q` end at the same spacetime event. -/
def MeetFuture (w : World) (p q : ℕ) : Prop :=
  ∃ t : ℝ, w.death p = (t : EReal) ∧ w.death q = (t : EReal) ∧ w.pos p t = w.pos q t

/-- `p` and `q` begin at the same spacetime event. -/
def MeetPast (w : World) (p q : ℕ) : Prop :=
  ∃ t : ℝ, w.birth p = (t : EReal) ∧ w.birth q = (t : EReal) ∧ w.pos p t = w.pos q t

/-- A particle whose world line runs through `p` next runs through `q`, reversing its direction
in time. Electrons are traversed forward in time, so the line leaves an electron at its
annihilation; positrons are traversed backward, so the line leaves a positron at its creation.
Being one and the same particle, it keeps its mass, and its apparent charge is reversed. -/
def Joined (w : World) (p q : ℕ) : Prop :=
  w.charge q = -w.charge p ∧ w.mass q = w.mass p ∧
    ((w.charge p < 0 ∧ MeetFuture w p q) ∨ (0 < w.charge p ∧ MeetPast w p q))

/-- One-electron universe: all electrons and positrons are the successive segments, each
traversed exactly once, of a single zigzagging world line. The line is either open (segments
indexed by an interval of integers) or closed (segments indexed cyclically). -/
def Hypothesis (w : World) : Prop :=
  (∃ (I : Set ℤ) (_ : I.OrdConnected) (e : I ≃ w.particles),
      ∀ i j : I, j.1 = i.1 + 1 → Joined w (e i).1 (e j).1) ∨
  (∃ (n : ℕ) (_ : n ≠ 0) (e : ZMod n ≃ w.particles),
      ∀ i : ZMod n, Joined w (e i).1 (e (i + 1)).1)

/-- Finitely many eternal electrons at rest at distinct points. -/
def static (S : Set ℕ) (hne : S.Nonempty) (hfin : S.Finite) : World where
  particles := S
  nonempty := hne
  charge := fun _ => -1
  charge_ne := by intro p _; norm_num
  mass := fun _ => 1
  mass_pos := by intro p _; norm_num
  birth := fun _ => ⊥
  death := fun _ => ⊤
  birth_lt_death := fun _ _ => bot_lt_top
  pos := fun p _ => EuclideanSpace.single (0 : Fin 3) (p : ℝ)
  subluminal := by
    intro p _ s t hst _ _ _ _
    simp only [sub_self, norm_zero]
    exact abs_pos.mpr (sub_ne_zero.mpr hst)
  locally_finite := fun _ => hfin.subset (fun _ hp => hp.1)

theorem static_not_joined (S : Set ℕ) (hne : S.Nonempty) (hfin : S.Finite) (p q : ℕ) :
    ¬ Joined (static S hne hfin) p q := by
  intro h
  have h1 : (-1 : ℝ) = -(-1) := h.1
  norm_num at h1

def oneElectron : World := static {0} ⟨0, by simp⟩ (Set.toFinite _)

def twoElectrons : World := static {0, 1} ⟨0, by simp⟩ (Set.toFinite _)

theorem sat : ∃ w, Hypothesis w := by
  refine ⟨oneElectron, Or.inl ?_⟩
  have h0 : (0 : ℕ) ∈ oneElectron.particles := by simp [oneElectron, static]
  have hu : ∀ n : ℕ, n ∈ oneElectron.particles → n = 0 := by
    intro n hn
    simpa [oneElectron, static] using hn
  have z0 : (0 : ℤ) ∈ ({0} : Set ℤ) := by simp
  have zu : ∀ n : ℤ, n ∈ ({0} : Set ℤ) → n = 0 := by
    intro n hn
    simpa using hn
  have hI : ({0} : Set ℤ).OrdConnected := Set.ordConnected_singleton
  let e : ({0} : Set ℤ) ≃ oneElectron.particles :=
    { toFun := fun _ => ⟨0, h0⟩
      invFun := fun _ => ⟨0, z0⟩
      left_inv := fun x => Subtype.ext (zu x.1 x.2).symm
      right_inv := fun x => Subtype.ext (hu x.1 x.2).symm }
  refine ⟨{0}, hI, e, ?_⟩
  intro i j hij
  exfalso
  have hi := zu i.1 i.2
  have hj := zu j.1 j.2
  omega

theorem notAlways : ∃ w, ¬ Hypothesis w := by
  refine ⟨twoElectrons, ?_⟩
  have nj : ∀ p q : ℕ, ¬ Joined twoElectrons p q :=
    fun p q => static_not_joined _ _ _ p q
  have h0 : (0 : ℕ) ∈ twoElectrons.particles := by simp [twoElectrons, static]
  have h1 : (1 : ℕ) ∈ twoElectrons.particles := by simp [twoElectrons, static]
  rintro (⟨I, hI, e, h⟩ | ⟨n, hn, e, h⟩)
  · have key : ∀ i j : I, ¬ i.1 < j.1 := by
      intro i j hij
      have hm : i.1 + 1 ∈ I := hI.out i.2 j.2 ⟨by omega, by omega⟩
      exact nj _ _ (h i ⟨i.1 + 1, hm⟩ rfl)
    have hab : e.symm ⟨0, h0⟩ = e.symm ⟨1, h1⟩ :=
      Subtype.ext (le_antisymm (not_lt.mp (key _ _)) (not_lt.mp (key _ _)))
    have h2 := e.symm.injective hab
    have h01 : (0 : ℕ) = 1 := congrArg Subtype.val h2
    omega
  · exact nj _ _ (h 0)

-- @@ Stmt
/-- Particle `p` exists at coordinate time `t` (endpoints included). -/
def AliveAt (w : World) (p : ℕ) (t : ℝ) : Prop :=
  w.birth p ≤ (t : EReal) ∧ (t : EReal) ≤ w.death p

/-- If electrons or positrons exist at times `s ≤ u`, then some electron or positron exists at
every time in between: the universe never passes through an epoch empty of them. -/
def Result (w : World) : Prop :=
  ∀ p ∈ w.particles, ∀ q ∈ w.particles, ∀ s t u : ℝ,
    AliveAt w p s → AliveAt w q u → s ≤ t → t ≤ u → ∃ r ∈ w.particles, AliveAt w r t

-- @@ Proof
lemma alive_between (w : World) (p : ℕ) {a b t : ℝ} (ha : AliveAt w p a) (hb : AliveAt w p b)
    (hat : a ≤ t) (htb : t ≤ b) : AliveAt w p t :=
  ⟨ha.1.trans (EReal.coe_le_coe_iff.mpr hat), (EReal.coe_le_coe_iff.mpr htb).trans hb.2⟩

lemma joined_common (w : World) {p q : ℕ} (hp : p ∈ w.particles) (hq : q ∈ w.particles)
    (h : Joined w p q) : ∃ τ : ℝ, AliveAt w p τ ∧ AliveAt w q τ := by
  unfold Joined MeetFuture MeetPast at h
  rcases h with ⟨_, _, ⟨_, t, h1, h2, _⟩ | ⟨_, t, h1, h2, _⟩⟩
  · refine ⟨t, ⟨?_, h1.ge⟩, ⟨?_, h2.ge⟩⟩
    · rw [← h1]; exact (w.birth_lt_death p hp).le
    · rw [← h2]; exact (w.birth_lt_death q hq).le
  · refine ⟨t, ⟨h1.le, ?_⟩, ⟨h2.le, ?_⟩⟩
    · rw [← h1]; exact (w.birth_lt_death p hp).le
    · rw [← h2]; exact (w.birth_lt_death q hq).le

lemma chain_cover (w : World) (f : ℕ → ℕ) (m : ℕ)
    (hstep : ∀ k < m, ∃ τ : ℝ, AliveAt w (f k) τ ∧ AliveAt w (f (k + 1)) τ) :
    ∀ s u t : ℝ, AliveAt w (f 0) s → AliveAt w (f m) u →
      ((s ≤ t ∧ t ≤ u) ∨ (u ≤ t ∧ t ≤ s)) → ∃ k ≤ m, AliveAt w (f k) t := by
  induction m with
  | zero =>
    intro s u t hs hu hb
    rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨0, le_rfl, alive_between w _ hs hu h1 h2⟩
    · exact ⟨0, le_rfl, alive_between w _ hu hs h1 h2⟩
  | succ m ih =>
    intro s u t hs hu hb
    obtain ⟨τ, hτ1, hτ2⟩ := hstep m (Nat.lt_succ_self m)
    have ih' := ih (fun k hk => hstep k (Nat.lt_succ_of_lt hk))
    rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases le_total t τ with h | h
      · obtain ⟨k, hk, hk'⟩ := ih' s τ t hs hτ1 (Or.inl ⟨h1, h⟩)
        exact ⟨k, Nat.le_succ_of_le hk, hk'⟩
      · exact ⟨m + 1, le_rfl, alive_between w _ hτ2 hu h h2⟩
    · rcases le_total τ t with h | h
      · obtain ⟨k, hk, hk'⟩ := ih' s τ t hs hτ1 (Or.inr ⟨h, h2⟩)
        exact ⟨k, Nat.le_succ_of_le hk, hk'⟩
      · exact ⟨m + 1, le_rfl, alive_between w _ hu hτ2 h1 h⟩

open Classical in
def chainSeq (w : World) (I : Set ℤ) (e : I ≃ w.particles) (a : ℤ) (k : ℕ) : ℕ :=
  if hz : a + (k : ℤ) ∈ I then (e ⟨a + k, hz⟩).1 else 0

lemma chainSeq_eq (w : World) (I : Set ℤ) (e : I ≃ w.particles) (a : ℤ) (k : ℕ)
    (hz : a + (k : ℤ) ∈ I) : chainSeq w I e a k = (e ⟨a + k, hz⟩).1 := by
  unfold chainSeq
  rw [dif_pos hz]

lemma chain_case (w : World) (I : Set ℤ) (hI : I.OrdConnected) (e : I ≃ w.particles)
    (h : ∀ i j : I, j.1 = i.1 + 1 → Joined w (e i).1 (e j).1)
    (a b : I) (hab : a.1 ≤ b.1) (s u t : ℝ) (hs : AliveAt w (e a).1 s)
    (hu : AliveAt w (e b).1 u) (hb : (s ≤ t ∧ t ≤ u) ∨ (u ≤ t ∧ t ≤ s)) :
    ∃ r ∈ w.particles, AliveAt w r t := by
  have mem : ∀ k : ℕ, a.1 + (k : ℤ) ≤ b.1 → a.1 + (k : ℤ) ∈ I := fun k hk =>
    hI.out a.2 b.2 ⟨by omega, hk⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, a.1 + (m : ℤ) = b.1 := ⟨(b.1 - a.1).toNat, by omega⟩
  have f0 : chainSeq w I e a.1 0 = (e a).1 := by
    have h0 : a.1 + ((0 : ℕ) : ℤ) ≤ b.1 := by omega
    rw [chainSeq_eq w I e a.1 0 (mem 0 h0)]
    have : (⟨a.1 + ((0 : ℕ) : ℤ), mem 0 h0⟩ : I) = a := Subtype.ext (by simp)
    rw [this]
  have fm : chainSeq w I e a.1 m = (e b).1 := by
    rw [chainSeq_eq w I e a.1 m (mem m hm.le)]
    have : (⟨a.1 + (m : ℤ), mem m hm.le⟩ : I) = b := Subtype.ext hm
    rw [this]
  have hstep : ∀ k < m, ∃ τ : ℝ, AliveAt w (chainSeq w I e a.1 k) τ ∧
      AliveAt w (chainSeq w I e a.1 (k + 1)) τ := by
    intro k hk
    have hk1 : a.1 + ((k : ℕ) : ℤ) ≤ b.1 := by omega
    have hk2 : a.1 + ((k + 1 : ℕ) : ℤ) ≤ b.1 := by omega
    rw [chainSeq_eq w I e a.1 k (mem k hk1), chainSeq_eq w I e a.1 (k + 1) (mem (k + 1) hk2)]
    exact joined_common w (e _).2 (e _).2
      (h ⟨a.1 + (k : ℤ), mem k hk1⟩ ⟨a.1 + ((k + 1 : ℕ) : ℤ), mem (k + 1) hk2⟩
        (by show a.1 + ((k + 1 : ℕ) : ℤ) = a.1 + (k : ℤ) + 1; omega))
  obtain ⟨k, hk, hk'⟩ := chain_cover w (chainSeq w I e a.1) m hstep s u t
    (by rw [f0]; exact hs) (by rw [fm]; exact hu) hb
  have hkb : a.1 + ((k : ℕ) : ℤ) ≤ b.1 := by omega
  refine ⟨chainSeq w I e a.1 k, ?_, hk'⟩
  rw [chainSeq_eq w I e a.1 k (mem k hkb)]
  exact (e _).2

def cycleSeq (w : World) (n : ℕ) (e : ZMod n ≃ w.particles) (a : ZMod n) (k : ℕ) : ℕ :=
  (e (a + (k : ZMod n))).1

lemma cycle_case (w : World) (n : ℕ) (hn : n ≠ 0) (e : ZMod n ≃ w.particles)
    (h : ∀ i : ZMod n, Joined w (e i).1 (e (i + 1)).1)
    (a b : ZMod n) (s u t : ℝ) (hs : AliveAt w (e a).1 s)
    (hu : AliveAt w (e b).1 u) (hb : (s ≤ t ∧ t ≤ u) ∨ (u ≤ t ∧ t ≤ s)) :
    ∃ r ∈ w.particles, AliveAt w r t := by
  haveI : NeZero n := ⟨hn⟩
  have hstep : ∀ k < (b - a).val, ∃ τ : ℝ, AliveAt w (cycleSeq w n e a k) τ ∧
      AliveAt w (cycleSeq w n e a (k + 1)) τ := by
    intro k _
    unfold cycleSeq
    have : a + ((k + 1 : ℕ) : ZMod n) = (a + (k : ZMod n)) + 1 := by
      rw [Nat.cast_succ, add_assoc]
    rw [this]
    exact joined_common w (e _).2 (e _).2 (h _)
  have f0 : cycleSeq w n e a 0 = (e a).1 := by
    unfold cycleSeq
    simp
  have fm : cycleSeq w n e a (b - a).val = (e b).1 := by
    have : a + (((b - a).val : ℕ) : ZMod n) = b := by
      rw [ZMod.natCast_zmod_val]; ring
    unfold cycleSeq
    rw [this]
  obtain ⟨k, -, hk⟩ := chain_cover w (cycleSeq w n e a) _ hstep s u t
    (by rw [f0]; exact hs) (by rw [fm]; exact hu) hb
  exact ⟨cycleSeq w n e a k, (e _).2, hk⟩

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw p hp q hq s t u hs hu hst htu
  have hb : (s ≤ t ∧ t ≤ u) ∨ (u ≤ t ∧ t ≤ s) := Or.inl ⟨hst, htu⟩
  rcases hw with ⟨I, hI, e, h⟩ | ⟨n, hn, e, h⟩
  · have hs' : AliveAt w (e (e.symm ⟨p, hp⟩)).1 s := by rw [e.apply_symm_apply]; exact hs
    have hu' : AliveAt w (e (e.symm ⟨q, hq⟩)).1 u := by rw [e.apply_symm_apply]; exact hu
    rcases le_total (e.symm ⟨p, hp⟩).1 (e.symm ⟨q, hq⟩).1 with hle | hle
    · exact chain_case w I hI e h _ _ hle s u t hs' hu' hb
    · exact chain_case w I hI e h _ _ hle u s t hu' hs' hb.symm
  · have hs' : AliveAt w (e (e.symm ⟨p, hp⟩)).1 s := by rw [e.apply_symm_apply]; exact hs
    have hu' : AliveAt w (e (e.symm ⟨q, hq⟩)).1 u := by rw [e.apply_symm_apply]; exact hu
    exact cycle_case w n hn e h _ _ s u t hs' hu' hb

/-- Two electrons at rest at the origin, alive during `[0,1]` and `[2,3]`. -/
def gapWorld : World where
  particles := {0, 1}
  nonempty := ⟨0, by simp⟩
  charge := fun _ => -1
  charge_ne := by intro p _; norm_num
  mass := fun _ => 1
  mass_pos := by intro p _; norm_num
  birth := fun p => ((2 * (p : ℝ) : ℝ) : EReal)
  death := fun p => ((2 * (p : ℝ) + 1 : ℝ) : EReal)
  birth_lt_death := by
    intro p _
    exact EReal.coe_lt_coe_iff.mpr (by linarith)
  pos := fun _ _ => 0
  subluminal := by
    intro p _ s t hst _ _ _ _
    simp only [sub_self, norm_zero]
    exact abs_pos.mpr (sub_ne_zero.mpr hst)
  locally_finite := fun _ => (Set.toFinite ({0, 1} : Set ℕ)).subset (fun _ hp => hp.1)

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨gapWorld, fun hR => ?_⟩
  have h0 : (0 : ℕ) ∈ gapWorld.particles := by
    show (0 : ℕ) ∈ ({0, 1} : Set ℕ); simp
  have h1 : (1 : ℕ) ∈ gapWorld.particles := by
    show (1 : ℕ) ∈ ({0, 1} : Set ℕ); simp
  have a0 : AliveAt gapWorld 0 0 :=
    ⟨EReal.coe_le_coe_iff.mpr (by norm_num), EReal.coe_le_coe_iff.mpr (by norm_num)⟩
  have a1 : AliveAt gapWorld 1 2 :=
    ⟨EReal.coe_le_coe_iff.mpr (by norm_num), EReal.coe_le_coe_iff.mpr (by norm_num)⟩
  obtain ⟨r, _, hb, hd⟩ := hR 0 h0 1 h1 0 (3 / 2) 2 a0 a1 (by norm_num) (by norm_num)
  have hb' : 2 * (r : ℝ) ≤ 3 / 2 := EReal.coe_le_coe_iff.mp hb
  have hd' : (3 / 2 : ℝ) ≤ 2 * (r : ℝ) + 1 := EReal.coe_le_coe_iff.mp hd
  have hr1 : (r : ℝ) < 1 := by linarith
  have hr1' : r < 1 := by exact_mod_cast hr1
  have hr0 : r = 0 := by omega
  subst hr0
  norm_num at hd'
