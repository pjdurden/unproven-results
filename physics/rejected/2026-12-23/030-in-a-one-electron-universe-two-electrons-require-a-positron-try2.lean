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
/-- `a` (an electron) and `q` are annihilated together at time `T`, at one point,
with opposite charges and equal masses. -/
def PairAnnihilation (w : World) (a q : ℕ) (T : ℝ) : Prop :=
  w.charge a < 0 ∧ w.charge q = -w.charge a ∧ w.mass q = w.mass a ∧
    w.death a = (T : EReal) ∧ w.death q = (T : EReal) ∧ w.pos a T = w.pos q T

/-- `q` and `c` (an electron) are created together at time `B`, at one point,
with opposite charges and equal masses. -/
def PairCreation (w : World) (q c : ℕ) (B : ℝ) : Prop :=
  w.charge c < 0 ∧ w.charge q = -w.charge c ∧ w.mass q = w.mass c ∧
    w.birth q = (B : EReal) ∧ w.birth c = (B : EReal) ∧ w.pos q B = w.pos c B

def Result (w : World) : Prop :=
  ∀ p r : ℕ, p ∈ w.particles → r ∈ w.particles → w.charge p < 0 → w.charge r < 0 → p ≠ r →
    ∃ (a q c : ℕ) (B T : ℝ), a ∈ w.particles ∧ q ∈ w.particles ∧ c ∈ w.particles ∧
      (p = a ∨ p = c) ∧ PairAnnihilation w a q T ∧ PairCreation w q c B ∧
      B < T ∧ ‖w.pos a T - w.pos c B‖ < T - B

-- @@ Proof
theorem zigzag_vertex (w : World) (a q c : ℕ) (hq : q ∈ w.particles)
    (ha : w.charge a < 0) (h1 : Joined w a q) (h2 : Joined w q c) :
    ∃ B T : ℝ, PairAnnihilation w a q T ∧ PairCreation w q c B ∧
      B < T ∧ ‖w.pos a T - w.pos c B‖ < T - B := by
  obtain ⟨hc1, hm1, hx1⟩ := h1
  have hqpos : 0 < w.charge q := by linarith
  obtain ⟨hc2, hm2, hx2⟩ := h2
  have hA : MeetFuture w a q := by
    rcases hx1 with h | h
    · exact h.2
    · exact absurd h.1 (not_lt.mpr ha.le)
  have hC : MeetPast w q c := by
    rcases hx2 with h | h
    · exact absurd h.1 (not_lt.mpr hqpos.le)
    · exact h.2
  obtain ⟨T, hTa, hTq, hxT⟩ := hA
  obtain ⟨B, hBq, hBc, hxB⟩ := hC
  have hlt : (B : EReal) < (T : EReal) := by
    have := w.birth_lt_death q hq
    rw [hBq, hTq] at this
    exact this
  have hBT : B < T := EReal.coe_lt_coe_iff.mp hlt
  have hsub := w.subluminal q hq B T (ne_of_lt hBT) hBq.le
    (by rw [hTq]; exact hlt.le) (by rw [hBq]; exact hlt.le) hTq.ge
  have habs : |B - T| = T - B := by
    rw [abs_sub_comm]
    exact abs_of_pos (sub_pos.mpr hBT)
  rw [habs] at hsub
  refine ⟨B, T, ⟨ha, hc1, hm1, hTa, hTq, hxT⟩,
    ⟨by rw [hc2]; linarith, by rw [hc2]; ring, hm2.symm, hBq, hBc, hxB⟩, hBT, ?_⟩
  rw [hxT, ← hxB, norm_sub_rev]
  exact hsub

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw p r hp hr hpneg hrneg hpr
  rcases hw with ⟨I, hI, e, h⟩ | ⟨n, hn, e, h⟩
  · obtain ⟨i, hei⟩ : ∃ i : I, (e i).1 = p := ⟨e.symm ⟨p, hp⟩, by simp⟩
    obtain ⟨j, hej⟩ : ∃ j : I, (e j).1 = r := ⟨e.symm ⟨r, hr⟩, by simp⟩
    have hij : i ≠ j := by
      rintro rfl
      exact hpr (hei.symm.trans hej)
    have hij' : i.1 ≠ j.1 := fun h' => hij (Subtype.ext h')
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · have m1 : i.1 + 1 ∈ I := hI.out i.2 j.2 ⟨by omega, by omega⟩
      have hq_ne : i.1 + 1 ≠ j.1 := by
        intro heq
        have hc := (h i j heq.symm).1
        rw [hei, hej] at hc
        linarith
      have m2 : i.1 + 1 + 1 ∈ I := hI.out i.2 j.2 ⟨by omega, by omega⟩
      have hJ1 : Joined w (e i).1 (e ⟨i.1 + 1, m1⟩).1 := h i ⟨i.1 + 1, m1⟩ rfl
      have hJ2 : Joined w (e ⟨i.1 + 1, m1⟩).1 (e ⟨i.1 + 1 + 1, m2⟩).1 :=
        h ⟨i.1 + 1, m1⟩ ⟨i.1 + 1 + 1, m2⟩ rfl
      obtain ⟨B, T, hA, hC, hBT, hL⟩ :=
        zigzag_vertex w (e i).1 (e ⟨i.1 + 1, m1⟩).1 (e ⟨i.1 + 1 + 1, m2⟩).1
          (e ⟨i.1 + 1, m1⟩).2 (by rw [hei]; exact hpneg) hJ1 hJ2
      exact ⟨(e i).1, (e ⟨i.1 + 1, m1⟩).1, (e ⟨i.1 + 1 + 1, m2⟩).1, B, T,
        (e i).2, (e ⟨i.1 + 1, m1⟩).2, (e ⟨i.1 + 1 + 1, m2⟩).2,
        Or.inl hei.symm, hA, hC, hBT, hL⟩
    · exact absurd heq hij'
    · have m1 : i.1 - 1 ∈ I := hI.out j.2 i.2 ⟨by omega, by omega⟩
      have hq_ne : j.1 ≠ i.1 - 1 := by
        intro heq
        have hc := (h j i (by omega)).1
        rw [hei, hej] at hc
        linarith
      have m2 : i.1 - 1 - 1 ∈ I := hI.out j.2 i.2 ⟨by omega, by omega⟩
      have hJ1 : Joined w (e ⟨i.1 - 1 - 1, m2⟩).1 (e ⟨i.1 - 1, m1⟩).1 :=
        h ⟨i.1 - 1 - 1, m2⟩ ⟨i.1 - 1, m1⟩ (by show i.1 - 1 = i.1 - 1 - 1 + 1; omega)
      have hJ2 : Joined w (e ⟨i.1 - 1, m1⟩).1 (e i).1 :=
        h ⟨i.1 - 1, m1⟩ i (by show i.1 = i.1 - 1 + 1; omega)
      have hneg : w.charge (e ⟨i.1 - 1 - 1, m2⟩).1 < 0 := by
        have h1 := hJ1.1
        have h2 := hJ2.1
        rw [hei] at h2
        linarith
      obtain ⟨B, T, hA, hC, hBT, hL⟩ :=
        zigzag_vertex w (e ⟨i.1 - 1 - 1, m2⟩).1 (e ⟨i.1 - 1, m1⟩).1 (e i).1
          (e ⟨i.1 - 1, m1⟩).2 hneg hJ1 hJ2
      exact ⟨(e ⟨i.1 - 1 - 1, m2⟩).1, (e ⟨i.1 - 1, m1⟩).1, (e i).1, B, T,
        (e ⟨i.1 - 1 - 1, m2⟩).2, (e ⟨i.1 - 1, m1⟩).2, (e i).2,
        Or.inr hei.symm, hA, hC, hBT, hL⟩
  · obtain ⟨i, hei⟩ : ∃ i : ZMod n, (e i).1 = p := ⟨e.symm ⟨p, hp⟩, by simp⟩
    have hJ1 := h i
    have hJ2 := h (i + 1)
    obtain ⟨B, T, hA, hC, hBT, hL⟩ :=
      zigzag_vertex w (e i).1 (e (i + 1)).1 (e (i + 1 + 1)).1
        (e (i + 1)).2 (by rw [hei]; exact hpneg) hJ1 hJ2
    exact ⟨(e i).1, (e (i + 1)).1, (e (i + 1 + 1)).1, B, T,
      (e i).2, (e (i + 1)).2, (e (i + 1 + 1)).2,
      Or.inl hei.symm, hA, hC, hBT, hL⟩

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨twoElectrons, ?_⟩
  intro hR
  have h0 : (0 : ℕ) ∈ twoElectrons.particles := by simp [twoElectrons, static]
  have h1 : (1 : ℕ) ∈ twoElectrons.particles := by simp [twoElectrons, static]
  have c0 : twoElectrons.charge 0 < 0 := by
    show (-1 : ℝ) < 0
    norm_num
  have c1 : twoElectrons.charge 1 < 0 := by
    show (-1 : ℝ) < 0
    norm_num
  obtain ⟨a, q, c, B, T, -, -, -, -, hA, -⟩ := hR 0 1 h0 h1 c0 c1 (by norm_num)
  have hd : (⊤ : EReal) = (T : EReal) := hA.2.2.2.1
  exact EReal.coe_ne_top T hd.symm
