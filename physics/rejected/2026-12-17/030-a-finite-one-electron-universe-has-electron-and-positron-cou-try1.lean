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
/-- The electrons: existing particles with negative charge. -/
def electrons (w : World) : Set ℕ := {p | p ∈ w.particles ∧ w.charge p < 0}

/-- The positrons: existing particles with positive charge. -/
def positrons (w : World) : Set ℕ := {p | p ∈ w.particles ∧ 0 < w.charge p}

/-- In a universe with finitely many particles, the numbers of electrons and positrons
differ by at most one. -/
def Result (w : World) : Prop :=
  w.particles.Finite →
    (electrons w).ncard ≤ (positrons w).ncard + 1 ∧
      (positrons w).ncard ≤ (electrons w).ncard + 1

-- @@ Proof
theorem exists_succ (w : World) (hw : Hypothesis w) : ∃ R : ℕ → ℕ → Prop,
    (∀ p q, R p q → q ∈ w.particles ∧ Joined w p q) ∧
    (∀ p p' q, R p q → R p' q → p = p') ∧
    (∀ p ∈ w.particles, ∀ p' ∈ w.particles,
      (¬ ∃ q, R p q) → (¬ ∃ q, R p' q) → p = p') := by
  rcases hw with ⟨I, hI, e, h⟩ | ⟨n, hn, e, h⟩
  · refine ⟨fun p q => ∃ (hp : p ∈ w.particles) (hq : q ∈ w.particles),
        (e.symm ⟨q, hq⟩).1 = (e.symm ⟨p, hp⟩).1 + 1, ?_, ?_, ?_⟩
    · rintro p q ⟨hp, hq, hidx⟩
      refine ⟨hq, ?_⟩
      have := h (e.symm ⟨p, hp⟩) (e.symm ⟨q, hq⟩) hidx
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
      exact this
    · rintro p p' q ⟨hp, hq, h1⟩ ⟨hp', hq', h2⟩
      have h3 : (e.symm ⟨p, hp⟩).1 + 1 = (e.symm ⟨p', hp'⟩).1 + 1 := h1.symm.trans h2
      have h4 : e.symm ⟨p, hp⟩ = e.symm ⟨p', hp'⟩ := Subtype.ext (add_right_cancel h3)
      exact congrArg Subtype.val (e.symm.injective h4)
    · intro p hp p' hp' hnp hnp'
      have key : ∀ (r : ℕ) (hr : r ∈ w.particles),
          (¬ ∃ q, ∃ (hp : r ∈ w.particles) (hq : q ∈ w.particles),
            (e.symm ⟨q, hq⟩).1 = (e.symm ⟨r, hp⟩).1 + 1) →
          (e.symm ⟨r, hr⟩).1 + 1 ∉ I := by
        intro r hr hn hm
        apply hn
        refine ⟨(e ⟨_, hm⟩).1, hr, (e ⟨_, hm⟩).2, ?_⟩
        first
        | simp
        | rw [Subtype.coe_eta, Equiv.symm_apply_apply]
      have hi := key p hp hnp
      have hj := key p' hp' hnp'
      have hij : e.symm ⟨p, hp⟩ = e.symm ⟨p', hp'⟩ := by
        apply Subtype.ext
        rcases lt_trichotomy (e.symm ⟨p, hp⟩).1 (e.symm ⟨p', hp'⟩).1 with hlt | heq | hgt
        · exfalso
          apply hi
          exact hI.out (e.symm ⟨p, hp⟩).2 (e.symm ⟨p', hp'⟩).2 ⟨by omega, by omega⟩
        · exact heq
        · exfalso
          apply hj
          exact hI.out (e.symm ⟨p', hp'⟩).2 (e.symm ⟨p, hp⟩).2 ⟨by omega, by omega⟩
      exact congrArg Subtype.val (e.symm.injective hij)
  · refine ⟨fun p q => ∃ (hp : p ∈ w.particles) (hq : q ∈ w.particles),
        e.symm ⟨q, hq⟩ = e.symm ⟨p, hp⟩ + 1, ?_, ?_, ?_⟩
    · rintro p q ⟨hp, hq, hidx⟩
      refine ⟨hq, ?_⟩
      have := h (e.symm ⟨p, hp⟩)
      rw [← hidx, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
      exact this
    · rintro p p' q ⟨hp, hq, h1⟩ ⟨hp', hq', h2⟩
      have h3 : e.symm ⟨p, hp⟩ + 1 = e.symm ⟨p', hp'⟩ + 1 := h1.symm.trans h2
      exact congrArg Subtype.val (e.symm.injective (add_right_cancel h3))
    · intro p hp p' _ hnp _
      exfalso
      apply hnp
      refine ⟨(e (e.symm ⟨p, hp⟩ + 1)).1, hp, (e (e.symm ⟨p, hp⟩ + 1)).2, ?_⟩
      first
      | simp
      | rw [Subtype.coe_eta, Equiv.symm_apply_apply]

theorem count_le (S A B D : Set ℕ) (σ : ℕ → ℕ) (hA : A ⊆ S) (hAf : A.Finite)
    (hBf : B.Finite) (hmap : ∀ p ∈ A, p ∈ D → σ p ∈ B) (hinj : Set.InjOn σ D)
    (hsub : ∀ p ∈ S, ∀ p' ∈ S, p ∉ D → p' ∉ D → p = p') :
    A.ncard ≤ B.ncard + 1 := by
  have h1 : (A ∩ D).ncard ≤ B.ncard := by
    first
    | exact Set.ncard_le_ncard_of_injOn σ (fun p hp => hmap p hp.1 hp.2)
        (Set.InjOn.mono (fun x hx => hx.2) hinj) hBf
    | (rw [← Set.ncard_image_of_injOn (Set.InjOn.mono (fun x hx => hx.2) hinj)]
       exact Set.ncard_le_ncard (by
         rintro _ ⟨p, hp, rfl⟩
         exact hmap p hp.1 hp.2) hBf)
  have h2 : (A \ D).ncard ≤ 1 := by
    rcases (A \ D).eq_empty_or_nonempty with h | ⟨a, ha⟩
    · simp [h]
    · have hs : A \ D ⊆ {a} := fun b hb => by
        rw [Set.mem_singleton_iff]
        exact hsub b (hA hb.1) a (hA ha.1) hb.2 ha.2
      calc (A \ D).ncard ≤ ({a} : Set ℕ).ncard := Set.ncard_le_ncard hs (Set.finite_singleton a)
        _ = 1 := Set.ncard_singleton a
  have h3 : A.ncard ≤ (A ∩ D).ncard + (A \ D).ncard := by
    have e1 : A ∩ D ∪ A \ D = A := Set.inter_union_diff A D
    calc A.ncard = (A ∩ D ∪ A \ D).ncard := by rw [e1]
      _ ≤ (A ∩ D).ncard + (A \ D).ncard := Set.ncard_union_le _ _
  omega

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw hfin
  obtain ⟨R, hR, hinj, hsub⟩ := exists_succ w hw
  have H : ∀ p, (∃ q, R p q) → ∃ q, R p q := fun p h => h
  choose! σ hσ using H
  have hinjσ : Set.InjOn σ {p | ∃ q, R p q} := by
    intro p hp p' hp' hpp
    exact hinj p p' (σ p) (hσ p hp) (by rw [hpp]; exact hσ p' hp')
  have hsub' : ∀ p ∈ w.particles, ∀ p' ∈ w.particles,
      p ∉ {p | ∃ q, R p q} → p' ∉ {p | ∃ q, R p q} → p = p' :=
    fun p hp p' hp' h1 h2 => hsub p hp p' hp' h1 h2
  have hEf : (electrons w).Finite :=
    hfin.subset (fun p (hp : p ∈ w.particles ∧ w.charge p < 0) => hp.1)
  have hPf : (positrons w).Finite :=
    hfin.subset (fun p (hp : p ∈ w.particles ∧ 0 < w.charge p) => hp.1)
  constructor
  · refine count_le w.particles (electrons w) (positrons w) {p | ∃ q, R p q} σ
      (fun p (hp : p ∈ w.particles ∧ w.charge p < 0) => hp.1) hEf hPf ?_ hinjσ hsub'
    intro p hp hD
    have hp' : p ∈ w.particles ∧ w.charge p < 0 := hp
    obtain ⟨hq, hj⟩ := hR p (σ p) (hσ p hD)
    show σ p ∈ w.particles ∧ 0 < w.charge (σ p)
    refine ⟨hq, ?_⟩
    rw [hj.1]
    linarith [hp'.2]
  · refine count_le w.particles (positrons w) (electrons w) {p | ∃ q, R p q} σ
      (fun p (hp : p ∈ w.particles ∧ 0 < w.charge p) => hp.1) hPf hEf ?_ hinjσ hsub'
    intro p hp hD
    have hp' : p ∈ w.particles ∧ 0 < w.charge p := hp
    obtain ⟨hq, hj⟩ := hR p (σ p) (hσ p hD)
    show σ p ∈ w.particles ∧ w.charge (σ p) < 0
    refine ⟨hq, ?_⟩
    rw [hj.1]
    linarith [hp'.2]

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨twoElectrons, fun h => ?_⟩
  have hf : twoElectrons.particles.Finite := by
    show ({0, 1} : Set ℕ).Finite
    exact Set.toFinite _
  have hE : electrons twoElectrons = {0, 1} := by
    ext p
    norm_num [electrons, twoElectrons, static]
  have hP : positrons twoElectrons = ∅ := by
    ext p
    norm_num [positrons, twoElectrons, static]
  have h2 : ({0, 1} : Set ℕ).ncard = 2 := by
    first
    | exact Set.ncard_pair (by norm_num)
    | (rw [Set.ncard_insert_of_not_mem (by simp) (Set.toFinite _), Set.ncard_singleton])
  have := (h hf).1
  rw [hE, hP, Set.ncard_empty, h2] at this
  omega
