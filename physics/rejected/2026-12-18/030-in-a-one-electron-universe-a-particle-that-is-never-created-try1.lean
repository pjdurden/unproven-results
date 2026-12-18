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
/-- A particle that is never created and never annihilated. -/
def Eternal (w : World) (p : ℕ) : Prop := w.birth p = ⊥ ∧ w.death p = ⊤

/-- Any particle that exists forever, with no creation and no annihilation event,
is the only particle in the universe. -/
def Result (w : World) : Prop :=
  ∀ p ∈ w.particles, w.birth p = ⊥ → w.death p = ⊤ → w.particles = {p}

-- @@ Proof
theorem joined_left {w : World} {a b : ℕ} (h : Joined w a b)
    (hb : w.birth a = ⊥) (hd : w.death a = ⊤) : False := by
  unfold Joined MeetFuture MeetPast at h
  obtain ⟨_, _, ⟨_, t, h1, _, _⟩ | ⟨_, t, h1, _, _⟩⟩ := h
  · rw [h1] at hd
    exact EReal.coe_ne_top t hd
  · rw [h1] at hb
    exact EReal.coe_ne_bot t hb

theorem joined_right {w : World} {a b : ℕ} (h : Joined w a b)
    (hb : w.birth b = ⊥) (hd : w.death b = ⊤) : False := by
  unfold Joined MeetFuture MeetPast at h
  obtain ⟨_, _, ⟨_, t, _, h2, _⟩ | ⟨_, t, _, h2, _⟩⟩ := h
  · rw [h2] at hd
    exact EReal.coe_ne_top t hd
  · rw [h2] at hb
    exact EReal.coe_ne_bot t hb

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hH p hp hb hd
  rcases hH with ⟨I, hI, e, h⟩ | ⟨n, hn, e, h⟩
  · obtain ⟨i, hi⟩ : ∃ i, e i = ⟨p, hp⟩ := ⟨e.symm ⟨p, hp⟩, e.apply_symm_apply _⟩
    have hep : (e i).1 = p := by rw [hi]
    rw [← hep] at hb hd
    have hsucc : (i.1 + 1) ∉ I := by
      intro hm
      have hj := h i ⟨i.1 + 1, hm⟩ rfl
      exact joined_left hj hb hd
    have hpred : (i.1 - 1) ∉ I := by
      intro hm
      have hj := h ⟨i.1 - 1, hm⟩ i (by show i.1 = i.1 - 1 + 1; omega)
      exact joined_right hj hb hd
    have hall : ∀ j : I, j = i := by
      intro j
      apply Subtype.ext
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hm : i.1 - 1 ∈ I := hI.out j.2 i.2 ⟨by omega, by omega⟩
        exact hpred hm
      · have hm : i.1 + 1 ∈ I := hI.out i.2 j.2 ⟨by omega, by omega⟩
        exact hsucc hm
    ext q
    constructor
    · intro hq
      have hj := hall (e.symm ⟨q, hq⟩)
      have h2 : (e (e.symm ⟨q, hq⟩)).1 = (e i).1 := by rw [hj]
      rw [Equiv.apply_symm_apply, hep] at h2
      exact Set.mem_singleton_iff.mpr h2
    · intro hq
      rw [Set.mem_singleton_iff.mp hq]
      exact hp
  · obtain ⟨i, hi⟩ : ∃ i, e i = ⟨p, hp⟩ := ⟨e.symm ⟨p, hp⟩, e.apply_symm_apply _⟩
    have hep : (e i).1 = p := by rw [hi]
    rw [← hep] at hb hd
    exact (joined_left (h i) hb hd).elim

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨twoElectrons, fun h => ?_⟩
  have h0 : (0 : ℕ) ∈ twoElectrons.particles := by simp [twoElectrons, static]
  have h1 : (1 : ℕ) ∈ twoElectrons.particles := by simp [twoElectrons, static]
  have hs := h 0 h0 rfl rfl
  rw [hs] at h1
  have h10 : (1 : ℕ) = 0 := Set.mem_singleton_iff.mp h1
  omega
